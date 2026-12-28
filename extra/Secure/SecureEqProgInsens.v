From Coinduction Require Import all.
From Stdlib Require Import Morphisms Program.Basics.

From ITree Require Import
     Axioms
     Basics.Pointwise
     ITree
     ITreeFacts.

From ITree.Extra Require Import
     Secure.SecureEqHalt
.


Import Monads.
Import MonadNotation.
#[local] Open Scope monad_scope.


(* will need more propositional constraints on Preorders *)

Section SecureProgInsens.
  Context (b1 b2 : bool).
  Context {E : Type -> Type} {R1 R2 : Type}.
  Context (Label : Preorder).
  Context (priv : forall A, E A -> L).
  Context (RR : R1 -> R2 -> Prop).

  (*
  Context (RE : forall A, E A -> E A -> A -> A -> Prop).
  want it to be an equivalence
  *)

  Variant pi_secure_eqitF (l : L) (sim : itree E R1 -> itree E R2 -> Prop) : itree' E R1 -> itree' E R2 -> Prop :=

    (* eqitF constructors *)
    | pisecEqRet r1 r2 : RR r1 r2 -> pi_secure_eqitF l sim (RetF r1) (RetF r2)
    | pisecEqTau t1 t2 : sim t1 t2 -> pi_secure_eqitF l sim (TauF t1) (TauF t2)
    | pisecEqTauL t1 t2 (CHECK : b1) : sim t1 t2 -> pi_secure_eqitF l sim (TauF t1) (observe t2)
    | pisecEqTauR t1 t2 (CHECK : b2) : sim t1 t2 -> pi_secure_eqitF l sim (observe t1) (TauF t2)
    (* info_flow protecting coinductive constructors *)
    | piEqVisPriv {A} (e : E A) k1 k2 (SECCHECK : leq (priv A e) l) :
        ((forall a, sim (k1 a) (k2 a) : Prop)) -> pi_secure_eqitF l sim (VisF e k1) (VisF e k2)
    | piEqVisUnPrivTauLCo {A} (e : E A) k1 t2 (SECCHECK : ~ leq (priv A e) l) :
        (forall a, sim (k1 a) t2) -> pi_secure_eqitF l sim (VisF e k1) (TauF t2)
    | piEqVisUnPrivTauRCo {A} (e : E A) t1 k2 (SECCHECK : ~ leq (priv A e) l) :
        (forall a, sim t1 (k2 a)) -> pi_secure_eqitF l sim (TauF t1) (VisF e k2)
    | piEqVisUnPrivVisCo {A B} (e1 : E A) (e2 : E B) k1 k2 (SECCHECK1 : ~ leq (priv A e1) l) (SECCHECK2 : ~ leq (priv B e2) l)
        :
        (forall a b, sim (k1 a) (k2 b)) -> pi_secure_eqitF l sim (VisF e1 k1) (VisF e2 k2)
    (* info_flow protecting inductive constructors *)
    | piEqVisUnPrivLInd {A} (e : E A) k1 t2 (CHECK : b1) (SECCHECK : ~ leq (priv A e) l) :
        (forall a, sim (k1 a) t2 ) ->
        pi_secure_eqitF l sim (VisF e k1) (observe t2)
    | piEqVisUnPrivRInd {A} (e : E A) t1 k2 (CHECK : b2) (SECCHECK : ~ leq (priv A e) l) :
        (forall a, sim t1 (k2 a) ) ->
        pi_secure_eqitF l sim (observe t1) (VisF e k2)
  .

  Hint Constructors pi_secure_eqitF : itree.

  Definition pi_secure_eqit_ (l : L) (sim : itree E R1 -> itree E R2 -> Prop) : itree E R1 -> itree E R2 -> Prop :=
    fun t1 t2 => pi_secure_eqitF l sim (observe t1) (observe t2).

  Hint Unfold pi_secure_eqit_ : itree.

  Lemma pi_secure_eqitF_mono l :
    Proper (respectful Coinduction.lattice.leq Coinduction.lattice.leq)
      (pi_secure_eqit_ l).
  Proof.
    intros!. red; red in H0.
    induction H0; try solve [constructor; intros; eauto 4 with itree; now apply H].
  Qed.

  Definition pi_secure_eqit_mon l := Build_mon (pi_secure_eqitF_mono l).

  Definition pi_eqit_secure l := gfp (pi_secure_eqit_mon l).

End SecureProgInsens.

#[export] Hint Constructors pi_secure_eqitF : itree.
#[global] Hint Constructors pi_secure_eqitF : itree.

Ltac unpriv_pi := try apply piEqVisUnPrivVisCo;
                  try apply piEqVisUnPrivTauLCo;
                  try apply piEqVisUnPrivTauRCo;
                  try apply piEqVisUnPrivLInd;
                  try apply piEqVisUnPrivRInd;
                  auto with itree; intros.

Ltac contra_size :=
  match goal with
  | [ Hemp : empty ?A, Hne : nonempty ?A |- _ ] => inv Hemp; inv Hne; contradiction end.

#[local] Ltac taul := apply pisecEqTauL; [auto|].
#[local] Ltac taur := apply pisecEqTauR; [auto|].

Lemma eqit_secure_imp_pi_eqit_scure b1 b2 E R1 R2 RR Label priv l : forall (t1 : itree E R1) (t2 : itree E R2),
    eqit_secure b1 b2 Label priv RR l t1 t2 -> pi_eqit_secure b1 b2 Label priv RR l t1 t2.
Proof.
  icoinduction c CIH. intros t1 t2 Hps. step in Hps.
  hinduction Hps before c; intros.
  - constructor; auto with itree.
  - constructor. apply CIH. apply H.
  - rewrite itree_eta'. constructor; auto with itree. eapply CIH. step. apply Hps.
  - rewrite itree_eta' at 1. constructor; auto with itree. eapply CIH. step. apply Hps.
  - constructor; auto with itree. intros. apply CIH. apply H.
  - unpriv_pi. eapply CIH; apply H.
  - unpriv_pi. eapply CIH; apply H.
  - unpriv_pi. eapply CIH; apply H.
  - unpriv_pi. eapply CIH. step. apply H.
  - unpriv_pi. eapply CIH. step. apply H.
  - unpriv_pi; inv SIZECHECK; contradiction.
  - unpriv_pi; inv SIZECHECK; contradiction.
  - unpriv_pi; inv SIZECHECK; contradiction.
  - unpriv_pi; inv SIZECHECK; contradiction.
Qed.


Lemma pi_eqit_secure_sym b1 b2 E R1 R2 RR Label priv l : forall (t1 : itree E R1) (t2 : itree E R2),
    pi_eqit_secure b1 b2 Label priv RR l t1 t2 -> pi_eqit_secure b2 b1 Label priv (flip RR) l t2 t1.
Proof.
  icoinduction c CIH. intros t1 t2 Hsec. step in Hsec.
  hinduction Hsec before c; intros; eauto 4 with itree;
  try (unpriv_pi; apply CIH; apply H; fail).
  constructor; auto. intros. apply CIH. apply H.
Qed.


Lemma pi_secure_eqit_mono : forall (b1 b2 b3 b4 : bool) E R1 R2 RR1 RR2 Label priv l
      (t1 : itree E R1) (t2 : itree E R2),
    (b1 -> b3) -> (b2 -> b4) -> (RR1 <= RR2) ->
    pi_eqit_secure b1 b2 Label priv RR1 l t1 t2 -> pi_eqit_secure b3 b4 Label priv RR2 l t1 t2.
Proof.
  intros. generalize dependent t2. revert t1. coinduction c CIH.
  intros t1 t2 Ht12. icbn.
  step in Ht12.
  hinduction Ht12 before l; intros;
  try (unpriv_pi; apply CIH; try red; eauto; fail);
  eauto 4 with itree.
  - constructor; auto. now apply H2.
  - constructor; intros; eauto. eapply CIH. apply H.
Qed.


Lemma pi_eqit_secure_spin b E R1 R2 (RR : R1 -> R2 -> Prop) Label priv l : forall (t1 : itree E R1),
    pi_eqit_secure b true Label priv RR l t1 (ITree.spin).
Proof.
  icoinduction c CIH. intros. cbn. constructor; auto.
Qed.

Lemma pi_eqit_secure_private_halt b E R1 R2 (RR : R1 -> R2 -> Prop) Label priv l A (e : E A) k:
  empty A -> ~ leq (priv A e) l -> forall (t1 : itree E R1),
    pi_eqit_secure b true Label priv RR l t1 (Vis e k).
Proof.
  intros HA Hleq t1. step. cbn. unpriv_pi. inv HA; contradiction.
Qed.

Lemma pi_eqit_secure_mixed_trans_aux1:
  forall (b2 : bool) (E : Type -> Type) (R1 : Type) (R2 : Type) (RR1 : R1 -> R2 -> Prop)
    (Label : Preorder) (priv : forall A : Type, E A -> L) (l : L) t1 t2,
    pi_eqit_secure true b2 Label priv RR1 l t1 (Tau t2)  ->
    pi_eqit_secure true b2 Label priv RR1 l t1 t2.
Proof.
  intros b2 E R1 R2 RR1 Label priv l. coinduction c CIH.
  intros t1 t2 Htau. step in Htau.
  icbn. cbn in *.
  inv Htau; eauto 4 with itree.
  - constructor; auto. apply (gfp_chain c). apply H1.
  - constructor; auto. apply CIH. step. rewrite <- H0. step in H1. apply H1.
  - apply (gfp_bchain c). apply H1.
  - unpriv_pi. apply (gfp_chain c). apply H1.
  - unpriv_pi. apply CIH. step. rewrite <- H0. specialize (H1 a). step in H1. apply H1.
Qed.

Lemma pi_eqit_secure_mixed_trans b1 b2 E R1 R2 R3 (RR1 : R1 -> R2 -> Prop) (RR2 : R2 -> R3 -> Prop)
      Label priv l : forall (t1 : itree E R1) t2 t3,
    pi_eqit_secure b1 b2 Label priv RR1 l t1 t2 -> eqit b1 b2 RR2 t2 t3 ->
    pi_eqit_secure b1 b2 Label priv (rcompose RR1 RR2) l t1 t3.
Proof.
  coinduction c CIH. intros t1 t2 t3 Hsec Heq.
  step in Heq. step in Hsec. icbn. cbn in *.
  hinduction Heq before c; intros.
  - inv Hsec; eauto 4 with itree; unpriv_pi.
    + rewrite itree_eta'. constructor; auto with itree. eapply CIH; eauto. step. rewrite H0. constructor. auto.
    + rewrite itree_eta'. unpriv_pi. eapply CIH; eauto. apply H1. step. rewrite H0. constructor; auto.
  - inv Hsec; eauto 4 with itree.
    + constructor. eapply CIH; eauto 4 with itree. step. rewrite H0. constructor; auto. now step in REL.
    + unpriv_pi. eapply CIH; eauto. apply H1.
    + unpriv_pi. eapply CIH. apply H1. step. rewrite H0. apply EqTauL; auto. now step in REL.
  - inv Hsec.
    + rewrite itree_eta'. constructor; auto. eapply CIH; eauto. step. rewrite H0. apply EqVis. apply REL.
    + ddestruction. subst. constructor; auto with itree. intros a. eapply CIH. apply H1. apply REL.
    + ddestruction. subst. unpriv_pi. eapply CIH. apply H1. apply REL.
    + ddestruction. subst. unpriv_pi. eapply CIH. apply H1. apply REL.
    + remember (VisF e k2) as ovis. rewrite itree_eta'. unpriv_pi. rewrite Heqovis. eapply CIH. apply H1. step. rewrite H0. apply EqVis. apply REL.
    + ddestruction. subst. unpriv_pi. eapply CIH. apply H1. apply REL.
  - eapply IHHeq; eauto. clear IHHeq. inv Hsec.
    + constructor; auto.
    + inv CHECK. constructor; auto. apply pi_eqit_secure_mixed_trans_aux1. step. rewrite <- H0. now step in H1.
    + now step in H1.
    + unpriv_pi.
    + inv CHECK0. unpriv_pi. apply pi_eqit_secure_mixed_trans_aux1. step. rewrite <- H0. specialize (H1 a). step in H1. apply H1.
  - constructor; auto. step. eapply IHHeq; eauto.
Qed.

Lemma pi_eqit_secure_RR_imp b1 b2 E R1 R2 (RR1 : R1 -> R2 -> Prop ) (RR2 : R1 -> R2 -> Prop)
      Label priv l : (forall r1 r2, RR1 r1 r2 -> RR2 r1 r2) ->
                     forall (t1 : itree E R1) (t2 : itree E R2),
      pi_eqit_secure b1 b2 Label priv RR1 l t1 t2 ->
      pi_eqit_secure b1 b2 Label priv RR2 l t1 t2.
Proof.
  intros Himp.
  icoinduction c CIH. intros t1 t2 Ht12. step in Ht12.
  hinduction Ht12 before c; intros; eauto 4 with itree;
  try ( constructor; auto; intros; eapply CIH; eauto; fail);
  try ( unpriv_pi; intros; eapply CIH; eauto; apply H; fail).
  constructor; auto. intros. eapply CIH. apply H.
Qed.

Ltac inv_eq_itree := 
  repeat match goal with 
  | [ H : eqitF false false _ _ (RetF _) _ |- _ ]   => inv H; try discriminate
  | [ H : eqitF false false _ _ _ (RetF _) |- _ ]   => inv H; try discriminate
  | [ H : eqitF false false _ _ (TauF _) _ |- _ ]   => inv H; try discriminate
  | [ H : eqitF false false _ _ _ (TauF _) |- _ ]   => inv H; try discriminate
  | [ H : eqitF false false _ _ (VisF _ _) _ |- _ ] => inv H; try discriminate
  | [ H : eqitF false false _ _ _ (VisF _ _) |- _ ] => inv H; try discriminate
  end. 

#[local] Ltac taul ::= eapply pisecEqTauL; [auto|].
#[local] Ltac taur ::= eapply pisecEqTauR; [auto|].

(* #[global] Instance pi_eqit_secure_proper_secureChain {E R1 R2}  Label priv (RR : R1 -> R2 -> Prop) l
  (c : Chain (pi_secure_eqit_mon true true Label priv RR l)) :
  Proper (euttge (E := E) eq ==> euttge eq ==> flip impl) (elem c).
Proof with eauto with itree. 
   unfold Proper, respectful, flip, impl.
  tower induction.
  clear c; intros c IH x x' EQx y y' EQy; step in EQx; step in EQy.
    intros EQ. icbn; icbn in EQ. 
    genobs x' ox'; genobs y' oy'.
    (* [hinduction] is not sufficient here, because [move] is unable to pass
         through [ox] to reach [x] *)
    revert x x' y y' Heqox' Heqoy' EQx EQy.
    induction EQ; intros.
    + clear x' y' Heqox' Heqoy'.
      genobs x ox.
      genret r1 or1.
      revert x Heqox.
      hinduction EQx before ox; try discriminate.
      * intros; subst; inv Heqor1. clear x Heqox.
        genobs y oy; genret r2 or2.
        revert y Heqoy.
        hinduction EQy before oy; try discriminate.
        subst; intros [=<-] ??...
        intros. rewrite itree_eta' at 1; taur. step. eapply IHEQy; eauto. 
      * intros; subst. taul. step. eapply IHEQx... 
    + clear x' y' Heqox' Heqoy'.
      genobs x ox.
      gentau t1 om1.
      revert x Heqox.
      hinduction EQx before ox; try discriminate.
      * intros [=<-] ? ??.
        clear x Heqox.
        genobs y oy; gentau t2 om2.
        revert y Heqoy.
        hinduction EQy before oy; try discriminate.
        intros [=<-] ??...
        intros. rewrite itree_eta' at 1.  
        taur.
        now step; eapply IHEQy.
      * intros; subst; taul; step; eapply IHEQx...
     + edestruct euttge_tau_r_inv; [step; eauto |].
      simpobs.
      taul.
      eapply IH.
      assert (euttge eq (Tau x0) (Tau t1)) by (now step).
      eapply euttge_tau_inv; eauto. unstep in EQy. apply EQy. assumption. 

    + edestruct euttge_tau_r_inv; [step; eauto |].
      simpobs.
      taur.
      eapply IH. 
      unstep in EQx. apply EQx. 
      assert (euttge eq (Tau x0) (Tau t2)) by (now step).
      eapply euttge_tau_inv; eauto.
      assumption. 
    + clear x' y' Heqox' Heqoy'.
      genobs x ox.
      genvis e k1 ot1.
      revert x Heqox.
      hinduction EQx before ox; try discriminate.
      * intros.
        apply eq_inv_VisF_weak in Heqot1 as (-> & ? & ?); cbn in *; subst.
        clear x Heqox.
        genobs y oy; genvis e k2 ot2.
        revert y Heqoy.
        hinduction EQy before oy; try discriminate.
        intros; apply eq_inv_VisF_weak in Heqot2 as (-> & ? & ?); cbn in *; subst; eauto 4 with itree.
        intros.
        rewrite itree_eta' at 1. taur.
        now step; eapply IHEQy.
      * intros; subst; taul; step; eapply IHEQx...
     + clear x' y' Heqox' Heqoy'.
      genobs x ox.
      genvis e k1 ot1.
      revert x Heqox.
      hinduction EQx before ox; try discriminate.
      * intros.
        apply eq_inv_VisF_weak in Heqot1 as (-> & ? & ?); cbn in *; subst.
        clear x Heqox.
        genobs y oy; genvis e k0 ot2.
        revert y Heqoy.  
        remember (TauF t2).
        hinduction EQy before oy; intros; subst; try discriminate.
        -- inv Heqi. constructor 6; intros; auto.  eapply IH. apply REL. apply REL0. apply H.  
        -- rewrite itree_eta' at 1. taur. 
        step. eapply IHEQy; eauto. 
      * intros; subst; taul; step; eapply IHEQx...
    + clear x' y' Heqox' Heqoy'.
      genobs y oy.
      genvis e k2 ot2.
      revert y Heqoy.
      hinduction EQy before oy; try discriminate.
      * intros.
        apply eq_inv_VisF_weak in Heqot2 as (-> & ? & ?); cbn in *; subst.
        clear y Heqoy.
        genobs x ox; genvis e k1 ot2.
        revert x Heqox.  
        remember (TauF t1).
        hinduction EQx before ox; intros; subst; try discriminate.
        -- inv Heqi. constructor 7; intros; auto.  eapply IH. apply REL. apply REL0. apply H.  
        -- rewrite itree_eta'. taul. 
        step. eapply IHEQx; eauto. 
      * intros; subst; taur; step; eapply IHEQy...
    + 
Qed.  *)

#[global] Instance pi_eqit_secure_proper_secureChain b1 b2 {E R1 R2} Label priv (RR : R1 -> R2 -> Prop) l
  (c : Chain (pi_secure_eqit_mon b1 b2 Label priv RR l)) :
  Proper (eq_itree (E := E) eq ==> eq_itree eq ==> flip impl) (elem c).
Proof.
  do 5 red. tower induction. intros CIH t1 t2 H12 t3 t4 H34 Hpi.
  icbn; icbn in Hpi. step in H12; step in H34. 
  induction Hpi; inv_eq_itree.
  (* ret and coinductive cases are simple *)
  1,2: eauto 4 with itree. 
  - taul. eapply CIH. apply REL. step; apply H34. assumption. 
  - taur. eapply CIH. step; apply H12. apply REL. assumption. 
  - ddestruction. evis.  
  - ddestruction. unpriv_pi. eapply CIH. apply REL0. apply REL. apply H. 
  - ddestruction. unpriv_pi. eapply CIH. apply REL. apply REL0. apply H.
  - ddestruction. unpriv_pi. eapply CIH. apply REL0. apply REL. apply H.
  - ddestruction. unpriv_pi. eapply CIH. apply REL. step; apply H34. apply H. 
  - ddestruction. unpriv_pi. eapply CIH. step; apply H12. apply REL. apply H.
Qed. 


#[global] Instance pi_eqit_secure_eq_itree_proper (b1 b2 : bool) {E} {Label priv l} {R1 R2 : Type} {RS : R1 -> R2 -> Prop} :
   Proper (@eq_itree E R1 R1 eq ==> eq_itree eq ==> flip impl)
          (pi_eqit_secure b1 b2 Label priv RS l).
Proof.
  eapply pi_eqit_secure_proper_secureChain with
    (c := chain_gfp (pi_secure_eqit_mon b1 b2 Label priv RS l)).
Qed.

Global Instance pi_eqit_secure_eutt_proper (b1 b2 : bool) {E} {Label priv l} {R1 R2 : Type} {RS : R1 -> R2 -> Prop} :
   Proper (@eutt E R1 R1 eq ==> eutt eq ==> flip impl)
          (pi_eqit_secure true true Label priv RS l).
Proof.
  intros t1 t2 Ht12 t3 t4 Ht34. intros Hsec.
  apply pi_eqit_secure_RR_imp with (RR1 := rcompose RS eq).
  intros r0 r3 Hr; inv Hr; auto.
  eapply pi_eqit_secure_mixed_trans; cycle 1.
  symmetry in Ht34. apply Ht34.
  apply pi_eqit_secure_sym in Hsec. apply pi_eqit_secure_sym.
  symmetry in Ht12.
  apply pi_eqit_secure_RR_imp with (RR1 := rcompose (flip RS) eq).
  intros r0 r3 Hr; inv Hr; auto.
  eapply pi_eqit_secure_mixed_trans; eauto.
Qed.


Lemma pi_eqit_secure_ret b1 b2 E Label priv l R1 R2 (RR : R1 -> R2 -> Prop) r1 r2 :
  RR r1 r2 -> @pi_eqit_secure b1 b2 E R1 R2 Label priv RR l (Ret r1) (Ret r2).
Proof.
  intros; step; constructor; auto.
Qed.

Section PiSecureBind.

Context (b1 b2 : bool) {E : Type -> Type}.
Context (Label : Preorder) (priv : forall A, E A -> L) (l : L).

(** All instances of [pi_secure_eqit_mon b1 b2 Label priv _ l] in parallel. *)
Definition pi_secure_eqitR_mon :
  mon (forall R1 R2, (R1 -> R2 -> Prop) -> itree E R1 -> itree E R2 -> Prop) :=
  pointwise3 (fun R1 R2 RR => pi_secure_eqit_mon b1 b2 Label priv RR l).

(** The most general bind lemma: both the first computations and the
  continuations need only be related by the chain. *)
Lemma pi_secure_eqit_bind_elem (c : Chain pi_secure_eqitR_mon) :
  forall {R1 R2 S1 S2} (RR : R1 -> R2 -> Prop) (RS : S1 -> S2 -> Prop)
    (t1 : itree E R1) (t2 : itree E R2) k1 k2,
  elem c _ _ RR t1 t2 ->
  (forall r1 r2, RR r1 r2 -> elem c _ _ RS (k1 r1) (k2 r2)) ->
  elem c _ _ RS (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  pattern (elem c). revert c. apply tower.
  - intros T HT R1 R2 S1 S2 RR RS t1 t2 k1 k2 Ht Hk x Hx.
    eapply (HT x Hx); [exact (Ht x Hx) | intros; now apply Hk].
  - intros c IH R1 R2 S1 S2 RR RS t1 t2 k1 k2 Ht Hk.
    assert (Hk' : forall r1 r2, RR r1 r2 -> elem c _ _ RS (k1 r1) (k2 r2)).
    { intros. apply (b_chain c). now apply Hk. }
    change (pi_secure_eqitF b1 b2 Label priv RR l (elem c _ _ RR) (observe t1) (observe t2)) in Ht.
    change (pi_secure_eqitF b1 b2 Label priv RS l (elem c _ _ RS)
      (observe (ITree.bind t1 k1)) (observe (ITree.bind t2 k2))).
    rewrite !observe_bind.
    destruct Ht; cbn; try rewrite <- observe_bind.
    + now apply Hk.
    + apply pisecEqTau. eapply IH; eauto.
    + apply pisecEqTauL; [assumption |]. eapply IH; eauto.
    + apply pisecEqTauR; [assumption |]. eapply IH; eauto.
    + apply piEqVisPriv; [assumption |]. intros. eapply IH; eauto.
    + apply piEqVisUnPrivTauLCo; [assumption |]. intros. eapply IH; eauto.
    + apply piEqVisUnPrivTauRCo; [assumption |]. intros. eapply IH; eauto.
    + apply piEqVisUnPrivVisCo; [assumption .. |]. intros. eapply IH; eauto.
    + apply piEqVisUnPrivLInd; [assumption .. |]. intros. eapply IH; eauto.
    + apply piEqVisUnPrivRInd; [assumption .. |]. intros. eapply IH; eauto.
Qed.

End PiSecureBind.

(** Specialization of [pi_secure_eqit_bind_elem] to coinduction on a single [RS]. *)
Lemma pi_secure_eqit_bind_elem_k b1 b2 E Label priv l R1 R2 S1 S2 (RR : R1 -> R2 -> Prop) (RS : S1 -> S2 -> Prop) k1 k2 :
  forall (t1 : itree E R1) (t2 : itree E R2)
  (c : Chain (pi_secure_eqit_mon b1 b2 Label priv RS l)),
    (forall (r1 : R1) (r2 : R2), RR r1 r2 -> elem c (k1 r1) (k2 r2) ) ->
    pi_eqit_secure b1 b2 Label priv RR l t1 t2 ->
    elem c (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  intros t1 t2 c Hk Ht.
  pose (b := fun R1 R2 (RR : R1 -> R2 -> Prop) => pi_secure_eqit_mon b1 b2 Label priv RR l).
  destruct (pointwise3_lift b S1 S2 RS c) as [c' H].
  apply H. apply (pi_secure_eqit_bind_elem _ _ _ _ _ c' RR).
  - apply (gfp_chain c'). now apply (pointwise3_gfp b R1 R2 RR t1 t2).
  - intros. apply H. auto.
Qed.

(** When the first computations are related at the same [RR] as the whole
  computations, they need only be related by the chain, so this
  applies to a coinduction hypothesis. *)
Lemma pi_secure_eqit_bind_elem_same b1 b2 E Label priv l R1 R2 (RR : R1 -> R2 -> Prop) k1 k2 :
  forall (t1 : itree E R1) (t2 : itree E R2)
  (c : Chain (pi_secure_eqit_mon b1 b2 Label priv RR l)),
    (forall r1 r2, RR r1 r2 -> elem c (k1 r1) (k2 r2)) ->
    elem c t1 t2 ->
    elem c (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  intros t1 t2 c Hk Ht.
  pose (b := fun R1 R2 (RR : R1 -> R2 -> Prop) => pi_secure_eqit_mon b1 b2 Label priv RR l).
  destruct (pointwise3_lift b R1 R2 RR c) as [c' H].
  apply H. apply (pi_secure_eqit_bind_elem _ _ _ _ _ c' RR).
  - now apply H.
  - intros. apply H. auto.
Qed.

#[local] Ltac by_coinduction CIH := eapply CIH; intros;
                                    try solve [now simpobs_subst];
                                    solve [now step; apply_foralls].

Lemma pi_eqit_secure_iter_bind_aux:
  forall (b1 b2 : bool) (E : Type -> Type) (B2 B1 A1 A2 : Type) (RA : A1 -> A2 -> Prop)
    (RB : B1 -> B2 -> Prop) (Label : Preorder)
    (priv : forall A : Type, E A -> L) (l : L) (body1 : A1 -> itree E (A1 + B1))
    (body2 : A2 -> itree E (A2 + B2))
    (c : Chain (pi_secure_eqit_mon b1 b2 Label priv RB l)),
    (forall (a1 : A1) (a2 : A2), RA a1 a2 -> elem c (ITree.iter body1 a1) (ITree.iter body2 a2)) ->
    forall (t1 : itree E (A1 + B1)) (t2 : itree E (A2 + B2)),
      pi_eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l t1 t2 ->
      elem c
             (ITree.bind t1
                         (fun lr : A1 + B1 =>
                            match lr with
                            | inl l0 => Tau (ITree.iter body1 l0)
                            | inr r0 => Ret r0
                            end))
             (ITree.bind t2
                         (fun lr : A2 + B2 =>
                            match lr with
                            | inl l0 => Tau (ITree.iter body2 l0)
                            | inr r0 => Ret r0
                            end)).
Proof.
  intros b1 b2 E B2 B1 A1 A2 RA RB Label priv l body1 body2 c.
  tower induction. intros CIH Hbody t1 t2 Ht12. step in Ht12. 
  icbn. genobs t1 ot1. genobs t2 ot2.
  hinduction Ht12 before E; intros. 
  #[local] Ltac break_observe := unfold observe; cbn; simpobs; cbn. 
  (* QUESTION: why does 'now step; apply Hbody' instead of auto fail? *)
  #[local] Ltac pi_solve CIH := constructor; auto; intros; by_coinduction CIH.
  - break_observe. inv H; cbn; eauto 4 with itree.
    constructor. now step; apply Hbody. 
  - break_observe. pi_solve CIH.
  - unfold observe at 1; cbn; simpobs. pi_solve CIH.
  - unfold observe at 2; cbn; simpobs. pi_solve CIH.
  - break_observe. pi_solve CIH.
  - break_observe. pi_solve CIH.
  - break_observe. pi_solve CIH.
  - break_observe. pi_solve CIH.
  - unfold observe at 1; cbn; simpobs. pi_solve CIH.
  - unfold observe at 2; cbn; simpobs. pi_solve CIH.
Qed. 


Lemma secure_eqit_iter b1 b2 E A1 A2 B1 B2 (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
                           Label priv l
                           (body1 : A1 -> itree E (A1 + B1) ) (body2 : A2 -> itree E (A2 + B2) ):
                           forall (a1 : A1) (a2 : A2), RA a1 a2 ->
  (forall a1 a2, RA a1 a2 -> pi_eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l (body1 a1) (body2 a2) ) ->
    pi_eqit_secure b1 b2 Label priv RB l (ITree.iter body1 a1) (ITree.iter body2 a2).
Proof.
  intros. rename H0 into Hbody. generalize dependent a2. revert a1.
  icoinduction c CIH.
  intros a1 a2 Ha. specialize (Hbody a1 a2 Ha) as Hbodya.
  step in Hbodya.
  remember (observe (body1 a1)).
  remember (observe (body2 a2)).
  hinduction Hbodya before E; intros; cbn; auto with itree.
  - break_observe. inv H; cbn; eauto 4 with itree. 
  - break_observe. constructor. 
    eapply pi_eqit_secure_iter_bind_aux; eauto.
    (* taul, taur hard *)
  - unfold observe at 1; cbn; simpobs. constructor; auto. ITree.fold_subst.
    rewrite unfold_iter. eapply pi_eqit_secure_iter_bind_aux; eauto. 
    now simpobs_subst.   
  - unfold observe at 2; cbn; simpobs. constructor; auto. ITree.fold_subst.
    rewrite unfold_iter. eapply pi_eqit_secure_iter_bind_aux; eauto. 
    now simpobs_subst.   
  - break_observe. constructor; auto. intro. eapply pi_eqit_secure_iter_bind_aux; eauto. apply H. 
  - break_observe. constructor; intros; auto. eapply pi_eqit_secure_iter_bind_aux; intros. 
    apply CIH; eauto. apply H. 
  - break_observe. constructor; intros; auto. eapply pi_eqit_secure_iter_bind_aux; eauto. 
    apply H. 
  - break_observe. constructor; intros; auto. eapply pi_eqit_secure_iter_bind_aux; eauto. 
    apply H. 
  - unfold observe at 1; cbn; simpobs; cbn. constructor; intros; auto. 
    rewrite unfold_iter. 
    eapply pi_eqit_secure_iter_bind_aux; eauto. now simpobs_subst. 
  - unfold observe at 2; cbn; simpobs; cbn. constructor; intros; auto. 
    rewrite unfold_iter. 
    eapply pi_eqit_secure_iter_bind_aux; eauto. now simpobs_subst. 
Qed. 

Lemma secure_eqit_ret : forall b1 b2 (E : Type -> Type) Label priv l (R1 R2 : Type) (RR : R1 -> R2 -> Prop) (r1 : R1) (r2 : R2),
    RR r1 r2 -> @eqit_secure b1 b2 E R1 R2 Label priv RR l (Ret r1) (Ret r2).
Proof.
  intros. step. constructor. auto.
Qed.
