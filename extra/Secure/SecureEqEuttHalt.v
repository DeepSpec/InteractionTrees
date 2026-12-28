From Coinduction Require Import all. 

From Stdlib Require Import Morphisms.

From ITree Require Import
     Axioms
     ITree
     ITreeFacts.

From ITree.Extra Require Import
     Secure.Labels
     Secure.SecureEqHalt
.

Import Monads.
Import MonadNotation.
#[local] Open Scope monad_scope.



#[local] Ltac taul := apply secEqTauL; [auto|].
#[local] Ltac taur := apply secEqTauR; [auto|].
#[local] Ltac inv_e H := inv H; try discriminate. 

#[global] Instance eq_itree_proper_secureChain {E R1 R2} b1 b2 Label priv (RR : R1 -> R2 -> Prop) l
  (c : Chain (secure_eqit_mon Label priv RR b1 b2 l)) : 
  Proper (eq_itree (E := E) eq ==> eq_itree eq ==> iff) (elem c).
  Proof with eauto with itree.
  unfold Proper, respectful; split; 
  rename H into EQx; rename H0 into EQy;
  rename x0 into x'; rename y0 into y'. 
  all: revert x y EQx x' y' EQy. 
  all: tower induction; 
       intros IH x x' EQx y y' EQy EQ; step in EQx; step in EQy.
  all: icbn; icbn in EQ; cbn in *. 
  1: genobs x ox; genobs y oy; 
    revert x x' y y' Heqox Heqoy EQx EQy.
  2: genobs x' ox'; genobs y' oy'; 
      revert x x' y y' Heqox' Heqoy' EQx EQy.
  all: induction EQ; intros. 
  5-8, 19-22 : inv_e EQx; inv_e EQy; ddestruction; subst; try contradiction; try contra_size; eauto with itree.
  
    + clear x y Heqox Heqoy.
      genobs x' ox'.
      genret r1 or1.
      revert x' Heqox'.
      hinduction EQx before ox'; try discriminate.
      * intros; subst; inv_e Heqor1. clear x' Heqox'.
        genobs y' oy'; genret r2 or2.
        revert y' Heqoy'.
        hinduction EQy before oy'; try discriminate.
        subst; intros [=<-] ??...
  (* the 2 proof bodies are identical from here.
     some automation above with the 5-8, 19-22 line, 
     and more could be done, though it really wants
     for better parallel machinery. just synced lines would be good. *)
    + inv_e EQx; inv_e EQy. constructor. eapply IH; eauto. 
    + inv_e EQx. taul. eapply IHEQ; eauto. now unstep. 
    + inv_e EQy. taur. eapply IHEQ; eauto. now unstep.
    + inv_e EQx; ddestruction. constructor; auto. intros. 
      eapply H0; eauto. now unstep. 
    + inv_e EQy; ddestruction. constructor; auto. intros. 
      eapply H0; eauto. now unstep. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 11; eauto. eapply IH. 
      2, 3: eauto. step. constructor. auto. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 12; eauto. eapply IH. 
      1, 3: eauto. step. constructor. auto. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 13; eauto. intro. eapply IH.
      3: apply H. step; now constructor. apply REL0. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 14; eauto. intro. eapply IH.
      3: apply H. apply REL.
       step; now constructor. 

  + clear x' y' Heqox' Heqoy'.
      genobs x ox.
      genret r1 or1.
      revert x Heqox.
      hinduction EQx before ox; try discriminate.
      * intros; subst; inv_e Heqor1. clear x Heqox.
        genobs y oy; genret r2 or2.
        revert y Heqoy.
        hinduction EQy before oy; try discriminate.
        subst; intros [=<-] ??...
    + inv_e EQx; inv_e EQy. constructor. eapply IH; eauto. 
    + inv_e EQx. taul. eapply IHEQ; eauto. now unstep. 
    + inv_e EQy. taur. eapply IHEQ; eauto. now unstep.
    + inv_e EQx; ddestruction. constructor; auto. intros. 
      eapply H0; eauto. now unstep. 
    + inv_e EQy; ddestruction. constructor; auto. intros. 
      eapply H0; eauto. now unstep. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 11; eauto. eapply IH. 
      2, 3: eauto. step. constructor. auto. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 12; eauto. eapply IH. 
      1, 3: eauto. step. constructor. auto. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 13; eauto. intro. eapply IH.
      3: apply H. step; now constructor. apply REL0. 
    + inv_e EQx; inv_e EQy; ddestruction; subst; try discriminate.  
      constructor 14; eauto. intro. eapply IH.
      3: apply H. apply REL.
       step; now constructor. 
Qed. 

#[global] Instance eq_itree_proper_secureChain_mon {E R1 R2} b1 b2 Label priv (RR : R1 -> R2 -> Prop) l
  (c : Chain (secure_eqit_mon Label priv RR b1 b2 l)) :
  Proper (eq_itree (E := E) eq ==> eq_itree eq ==> Basics.flip Basics.impl)
         (secure_eqit_mon Label priv RR b1 b2 l (elem c)).
Proof.
  repeat intro. eapply eq_itree_proper_secureChain with (c := chain_b c); eauto.
Qed.

Lemma tau_eqit_secure : forall E R1 R2 Label priv l RR (t1 : itree E R1) (t2 : itree E R2),
    eqit_secure Label priv RR true true l (Tau t1) t2 -> eqit_secure Label priv RR true true l t1 t2.
Proof.
  intros E R1 R2 Label priv l RR.  intros t1 t2 Hsec. step. 
  step in Hsec. cbn in *. remember (TauF t1) as x.
  hinduction Hsec before priv; intros; inv_e Heqx; eauto 4 with itree.
  - constructor; auto. now unstep. 
  - unpriv_ind. now unstep. 
  - now step in H.
Qed.

Lemma unpriv_e_eqit_secure : forall E A R1 R2 Label priv l RR (e : E A) (k : A -> itree E R1)
      (t : itree E R2),
    (~leq (priv A e) l ) ->
    eqit_secure Label priv RR true true l (Vis e k) t ->
    forall a, eqit_secure Label priv RR true true l (k a) t.
Proof.
  intros. generalize dependent t. rename H into Hunpriv. generalize dependent a.
  intros. step in H0. cbn in *. step. 
  remember (VisF e k) as x. genobs_clear t ot.
  hinduction H0 before l; intros; try inv_e Heqx;
    ddestruction; subst; try contradiction; try contra_size; auto.
  - constructor; auto. eapply IHsecure_eqitF; eauto.
  -  constructor; auto. now unstep. 
  - unpriv_ind. unstep.  apply H.
  - unpriv_ind. eapply H0; eauto.
  -  rewrite itree_eta'. now now unstep. 
Qed.


Lemma eses_au_vis_r: forall (E : Type -> Type) (R2 R1 : Type) (Label : Preorder)
                    (priv : forall A : Type, E A -> L) (l : L) (RR : R1 -> R2 -> Prop)
                    (r : itree E R1 -> itree E R2 -> Prop)
                    (m1 m2 : itree E R1),
    m1 ≈ m2 ->
    (forall (t1 t1' : itree E R1) (t2 : itree E R2),
        t1 ≈ t1' -> eqit_secure Label priv RR true true l t1 t2 -> r t1' t2) ->
    forall (X : Type) (e : E X) (k : X -> itree E R2),
      secure_eqitF Label priv RR true true l
        (eqit_secure Label priv RR true true l) (observe m1) (VisF e k) ->
      leq (priv X e) l ->
      secure_eqitF Label priv RR true true l r (observe m2) (VisF e k).
Proof.
  intros E R2 R1 Label priv l RR r m1 m2 REL CIH X e k Hsec SECCHECK.
  remember (VisF e k) as x. step in REL. rewrite Heqx.
  hinduction Hsec before E; intros; try inv_e Heqx; ddestruction; subst; try contradiction; auto.
  - eapply IHHsec; eauto.
    unstep. setoid_rewrite <- tau_eutt at 1. step. auto.
  -  remember (VisF e0 k1) as y.
    hinduction REL before CIH; intros; try inv_e Heqy; ddestruction; subst; auto.
    + constructor; auto. intros.
      eapply CIH; try apply H.
      apply REL.
    + constructor; eauto.
  - rewrite H2. remember (VisF e k1) as y.
    hinduction REL before e; intros; try inversion Heqy. ddestruction.
    + rewrite <- H2. unpriv_ind.  rewrite H2. eapply H0; eauto.
      Unshelve. all: auto. now now unstep. 
    + constructor; auto. eapply IHREL; eauto.
Qed.

Lemma eses_au_vis_l: forall (E : Type -> Type) (R2 R1 : Type) (Label : Preorder)
                    (priv : forall A : Type, E A -> L) (l : L) (RR : R1 -> R2 -> Prop)
                    (r : itree E R1 -> itree E R2 -> Prop)
                    (m1 m2 : itree E R2),
    m1 ≈ m2 ->
    (forall (t1 : itree E R1) (t2 t2' : itree E R2),
        t2 ≈ t2' -> eqit_secure Label priv RR true true l t1 t2 -> r t1 t2') ->
    forall (X : Type) (e : E X) (k : X -> itree E R1),
      secure_eqitF Label priv RR true true l
        (eqit_secure Label priv RR true true l) (VisF e k) (observe m1) ->
      leq (priv X e) l ->
      secure_eqitF Label priv RR true true l r (VisF e k) (observe m2).
Proof.
  intros E R2 R1 Label priv l RR r m1 m2 REL CIH X e k Hsec SECCHECK.
  remember (VisF e k) as x. step in REL. rewrite Heqx.
  hinduction Hsec before E; intros; try inv_e Heqx; ddestruction; subst; try contradiction; auto.
  - eapply IHHsec; eauto.
    unstep. setoid_rewrite <- tau_eutt at 1. step. auto.
  -  remember (VisF e0 k2) as y.
    hinduction REL before CIH; intros; try inv_e Heqy; ddestruction; subst; auto.
    + constructor; auto. intros.
      eapply CIH; try apply H.
      apply REL.
    + constructor; eauto.
  - rewrite H2. remember (VisF e k2) as y.
    hinduction REL before e; intros; try inversion Heqy. ddestruction.
    + rewrite <- H2. unpriv_ind.  rewrite H2. eapply H0; eauto.
      Unshelve. all: auto. now now unstep. 
    + constructor; auto. eapply IHREL; eauto.
Qed.

Lemma eses_aux_ret_r:
  forall (E : Type -> Type) (R2 R1 : Type) (Label : Preorder)
    (priv : forall A : Type, E A -> L) (l : L) (RR : R1 -> R2 -> Prop) (m1 m2 : itree E R1) (r0 : R2)
    (r : itree E R1 -> itree E R2 -> Prop),
    m1 ≈ m2 ->
    secure_eqitF Label priv RR true true l
      (eqit_secure Label priv RR true true l) (observe m1) (RetF r0) ->
    secure_eqitF Label priv RR true true l r (observe m2) (RetF r0).
Proof.
  intros E R2 R1 Label priv l RR m1 m2 r0 r Heutt Hsec.
  step in Heutt. remember (RetF r0) as x.
  rewrite Heqx. hinduction Hsec before E; intros; inv_e Heqx; auto with itree.
  - remember (RetF r1) as y.
    hinduction Heutt before E; intros; inv_e Heqy; auto with itree.
    constructor; auto. eapply IHHeutt; eauto.
  - eapply IHHsec; eauto. unstep. rewrite <- tau_eutt at 1. step. auto.
  - remember (VisF e k1) as y.
    hinduction Heutt before E; intros; inv_e Heqy; ddestruction; subst; auto.
    +  unpriv_ind. rewrite H2. eapply H0; eauto.
        now now unstep. 
    + constructor; auto. eapply IHHeutt; eauto.
Qed.

Definition classic_empty := Secure.Labels.classic_empty.
(* #[global] Instance eutt_secure_secure_eqit_mon 
    (c : Chain (secure_eqit_mon Label priv RR true true l)): 
    Proper (eutt eq ==> eq ==> Basics.flip Basics.impl)
     (elem c).
Proof.
  do 5 red. tower induction; subst. 
  clear c. intros c. intros CIH t1 t1' Heutt t2 _ <- Hsec. 
  step in Heutt. icbn; icbn in Hsec.  
  hinduction Heutt before E; intros; subst; auto with itree.
  (* - remember (RetF r2) as x. hinduction Hsec before E; intros; try inv_e Heqx; auto with itree.
    + constructor; auto. eapply IHHsec; eauto.
    + unpriv_ind. eapply H0; eauto. *)
  - genobs t2 ot2. clear Heqot2. 
    assert (Ht2 : (exists m3, ot2 = TauF m3) \/ (forall m3, ot2 <> TauF m3) ).
    { destruct ot2; eauto; right; repeat intro; discriminate. }
    (* because of the extra inductive cases this is not enough *)
    destruct Ht2 as [ [m3 Hm3] | Ht2 ].
    + subst.  constructor. eapply CIH; eauto. *)


Lemma eutt_secure_eqit_secure : forall E Label priv l R1 R2 RR (t1 t1': itree E R1) (t2 : itree E R2),
    t1 ≈ t1' -> eqit_secure Label priv RR true true l t1 t2 ->
    eqit_secure Label priv RR true true l t1' t2.
Proof.
  intros E Label priv l R1 R2 RR. icoinduction c CIH. intros t1 t1' t2 Heutt Hsec.
  step in Heutt. step in Hsec. 
  hinduction Heutt before E; intros; subst; auto with itree.
  - remember (RetF r2) as x. hinduction Hsec before E; intros; try inv_e Heqx; auto with itree.
    + constructor; auto. eapply IHHsec; eauto.
    + unpriv_ind. eapply H0; eauto.
  - genobs_clear t2 ot2.
    assert (Ht2 : (exists m3, ot2 = TauF m3) \/ (forall m3, ot2 <> TauF m3) ).
    { destruct ot2; eauto; right; repeat intro; discriminate. }
    (* because of the extra inductive cases this is not enough *)
    destruct Ht2 as [ [m3 Hm3] | Ht2 ].
    + subst.  constructor. eapply CIH; eauto.
      apply tau_eqit_secure. apply eqit_secure_sym. apply tau_eqit_secure.
      apply eqit_secure_sym. step. auto.
    + destruct ot2; try (exfalso; eapply Ht2; eauto; fail).
      *  rewrite itree_eta' at 1.
         eapply eses_aux_ret_r with (m1 := Tau m1); eauto.
         now do 2 rewrite tau_eutt.
      * assert (leq (priv _ e) l \/ ~ leq (priv _ e) l).
        { apply classic. }
        destruct H as [SECCHECK | SECCHECK]; destruct ( classic_empty X  ).
        ++  rewrite itree_eta' at 1. apply eses_au_vis_r with (m1 := Tau m1); auto.
           do 2 rewrite tau_eutt. auto.
        ++  rewrite itree_eta' at 1. apply eses_au_vis_r with (m1 := Tau m1); auto.
           do 2 rewrite tau_eutt. auto.
        ++ unpriv_halt. eapply CIH; eauto.
           apply tau_eqit_secure. step. auto.
        ++ unpriv_co.  eapply CIH.  apply REL.
           apply tau_eqit_secure.
           apply eqit_secure_sym.
           eapply unpriv_e_eqit_secure; eauto.
           apply eqit_secure_sym. step. auto.
  - assert (eqit_secure Label priv RR true true l (Vis e k1) t2 )
    by now step. 
    clear Hsec. rename H into Hsec.
    destruct (classic (leq (priv _ e) l ) ).
    + step in Hsec.   
      cbn in *. remember (VisF e k1) as x.
      hinduction Hsec before E; intros; inv_e Heqx; ddestruction; subst; try contradiction; auto.
      * constructor; auto. eapply IHHsec; eauto.
      * constructor; auto; intros. eapply CIH; try apply REL.  apply H.
      * rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
    + destruct (classic_empty u).
      * step in Hsec. cbn in *.
        destruct (observe t2).
        -- inv_e Hsec; contra_size.
        -- unpriv_halt. apply CIH with (t1 := Vis e k1).
           ++ step. constructor. auto.
           ++ inv_e Hsec; ddestruction; subst; try contradiction;  try contra_size. step. auto.
               auto.
        -- inv_e Hsec; ddestruction; subst; try contradiction; try contra_size.
           ++ unpriv_halt. apply CIH with (t1 := Vis e k1).
              { step. constructor. red. auto. }
              { rewrite H1 in H3. step. apply H3. }
           ++  unpriv_halt. apply CIH with (t1 := Vis e k1).
              { step. constructor. red. auto. }
              { apply H2. }
           ++  unpriv_halt. contra_size.
      * step in Hsec. cbn in *.
        destruct (observe t2).
        ++ eapply eses_aux_ret_r with (m1 := Vis e k1) (m2 := Vis e k2); eauto.
           step. constructor. red. auto.
        ++ unpriv_co. apply CIH with (t1 := k1 a); try apply REL.
           eapply unpriv_e_eqit_secure; eauto. apply eqit_secure_sym.
           apply tau_eqit_secure. apply eqit_secure_sym. step. auto.
        ++ destruct (classic (leq (priv _ e0) l )).
           ** rewrite itree_eta' at 1.
              eapply eses_au_vis_r with (m1 := Vis e k1); eauto.
              step. constructor. red. auto.
           ** destruct (classic_empty X).
              --- unpriv_halt. eapply CIH; try apply REL.
                  eapply unpriv_e_eqit_secure; eauto. step. auto.
              --- unpriv_co. eapply CIH; try apply REL.
                  (* eapply unpriv_e_eqit_secure; eauto. *)
                  do 2 (eapply unpriv_e_eqit_secure; eauto; apply eqit_secure_sym).
                  step. auto.
  - eapply IHHeutt; eauto. unstep.
    apply tau_eqit_secure. step. auto.
Qed.


Lemma eqit_secure_TauLR :
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop) (t0 : itree E R2)
    (t4 : itree E R3),
    eqit_secure Label priv RR2 b1 b2 l (Tau t0) (Tau t4) ->
    eqit_secure Label priv RR2 b1 b2 l t0 t4.
Proof.
  intros E R3 Label priv l b1 b2 R2 RR2.
  intros. step in H. cbn in *. step. cbn.
  remember (TauF t0) as x. remember (TauF t4) as y.
  hinduction H before b2; intros;  try discriminate.
  - inv_e Heqx; inv_e Heqy. now unstep. 
  - inv_e Heqx. inv_e H; eauto 4 with itree.
    +  unpriv_ind. now unstep. 
    + unpriv_ind. rewrite H1 in H2.
      specialize (H2 a). genobs (k1 a) ok1. clear Heqok1.
      remember (TauF t4) as y.
      hinduction H2 before b2; intros; inv_e Heqy; eauto 4 with itree.
      *  constructor; auto; now unstep. 
      *  unpriv_ind. now unstep. 
      * now step in H.
    + now step in H2.
  - inv_e Heqy. inv_e H; eauto 4 with itree.
    +  unpriv_ind. now unstep. 
    + rewrite H0 in H2. unpriv_ind. specialize (H2 a).
      genobs (k2 a) ok2. clear Heqok2.
      remember (TauF t0) as y.
      hinduction H2 before b2; intros; inv_e Heqy; eauto 4 with itree.
      *  constructor; auto. now unstep. 
      * unpriv_ind.  now unstep. 
      * now step in H.
    + now step in H2.
Qed.

Lemma eqit_secure_TauLVisR:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop),
    forall (t3 : itree E R2) (X : Type) (e : E X) (k : X -> itree E R3) (a : X),
      (~ leq (priv _ e) l) ->
      eqit_secure Label priv RR2 b1 b2 l (Tau t3) (Vis e k) ->
      eqit_secure Label priv RR2 b1 b2 l t3 (k a).
Proof.
  intros E R3 Label priv l b1 b2 R2 RR t3 A e k a He Hsec.
  step in Hsec. cbn in *.
  remember (TauF t3) as x. remember (VisF e k) as y.
  hinduction Hsec before b2; intros; try discriminate.
  - inv_e Heqx. inv_e CHECK.
    remember (VisF e k) as y. step. clear IHHsec.
    hinduction Hsec before b2; intros; inv_e Heqy; ddestruction;  subst;
    try contradiction; try contra_size; eauto 4 with itree.
    + constructor; auto.  now unstep. 
    + unpriv_ind.  now unstep. 
    +  specialize (H a). now step in H.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst.  apply H.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst. rewrite H2 in H.
    clear H0. clear H2 t1. remember (TauF t3) as x.
    step. specialize (H a).
    hinduction H before b2; intros; inv_e Heqx; try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    + now step in H.
  -   inv_e Heqx. inv_e Heqy. ddestruction; subst. contra_size.
Qed.

Lemma eqit_secure_TauRVisL:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (R2 : Type) RR2,
    forall (t3 : itree E R2) (X : Type) (e : E X) (k : X -> itree E R3) (a : X),
      (~ leq (priv _ e) l) ->
      eqit_secure Label priv RR2 b1 b2 l (Vis e k) (Tau t3)->
      eqit_secure Label priv RR2 b1 b2 l (k a) t3.
Proof.
  intros E R3 Label priv l b1 b2 R2 RR t3 A e k a He Hsec.
  step in Hsec. cbn in *.
  remember (TauF t3) as x. remember (VisF e k) as y.
  hinduction Hsec before b2; intros; try discriminate.
  - inv_e Heqx. inv_e CHECK. remember (VisF e k) as y. step. clear IHHsec.
    hinduction Hsec before b1; intros; inv_e Heqy; ddestruction; subst;
    try contradiction; eauto 4 with itree.
    + constructor; auto with itree.  now unstep. 
    + unpriv_ind.  now unstep. 
    + contra_size.
    + contra_size.
    +  specialize (H a). now step in H.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst.  apply H.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst.  rewrite H2 in H. inv_e CHECK.
    specialize (H a). step. remember (TauF t3) as y.
    hinduction H before b2; intros; inv_e Heqy; try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    + now step in H.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst. contra_size.
Qed.

Lemma eqit_secure_VisLR:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop) (A : Type)
    (e : E A) (k2 : A -> itree E R2),
    ~ leq (priv A e) l ->
    forall (X : Type) (e0 : E X) (k : X -> itree E R3) (a : A),
      ~ leq (priv X e0) l ->
      forall a0 : X,
        eqit_secure Label priv RR2 b1 b2 l (Vis e k2) (Vis e0 k) ->
        eqit_secure Label priv RR2 b1 b2 l (k2 a) (k a0).
Proof.
  intros E R3 Label priv l b1 b2 R2 RR2 A e k2 SECCHECK X e0 k a H0 a0 H1.
  step.
  step in H1. cbn in *. remember (VisF e k2) as x.
  remember (VisF e0 k) as y.
  hinduction H1 before l; intros; try discriminate.
  - inv_e Heqx. inv_e Heqy. ddestruction; subst. contradiction.
  -  inv_e Heqx. inv_e Heqy. ddestruction; subst. now unstep. 
  - inv_e Heqx. ddestruction; subst. inv_e CHECK. clear H0.
    specialize (H a).
    rewrite Heqy in H. clear Heqy. remember (VisF e1 k) as y.
    hinduction H before l; intros; inv_e Heqy; ddestruction; subst; try contradiction;
    try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    + unpriv_ind.  now unstep. 
    +  specialize (H a0). now step in H.
  - inv_e Heqy.  ddestruction; subst. inv_e CHECK. clear H0.
    rewrite Heqx in H. specialize (H a0).
    remember (VisF e0 k0) as y.
    hinduction H before b1; intros; inv_e Heqy; ddestruction; subst; try contradiction;
    try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  specialize (H a). now step in H.
  - inv_e Heqx; inv_e Heqy; ddestruction; subst. contra_size.
  - inv_e Heqx; inv_e Heqy; ddestruction; subst. contra_size.
Qed.

Lemma eqit_secure_private_VisLR:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop) (A : Type)
    (e : E A) (k2 : A -> itree E R2),
    nonempty A ->
    ~ leq (priv A e) l ->
    forall (X : Type) (e0 : E X) (k : X -> itree E R3),
      ~ leq (priv X e0) l ->
      nonempty X ->
      (forall a a0,
        eqit_secure Label priv RR2 b1 b2 l (k2 a) (k a0)) ->
        eqit_secure Label priv RR2 b1 b2 l (Vis e k2) (Vis e0 k) .
Proof.
  intros. step. cbn. unpriv_co.
Qed.

Lemma eqit_secure_private_VisL:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b2 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop) (A : Type)
    (e : E A) (k2 : A -> itree E R2) (t : itree E R3),
    nonempty A ->
    ~ leq (priv A e) l ->
    (forall a,
        eqit_secure Label priv RR2 true b2 l (k2 a) t) ->
        eqit_secure Label priv RR2 true b2 l (Vis e k2) t .
Proof.
  intros. step. cbn. unpriv_ind. unstep. apply H1.
Qed.

Lemma eqit_secure_private_VisR:
  forall (E : Type -> Type) (R3 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 : bool) (R2 : Type) (RR2 : R2 -> R3 -> Prop) (A : Type)
    (e : E A) (k2 : A -> itree E R3) (t : itree E R2),
    nonempty A ->
    ~ leq (priv A e) l ->
    (forall a,
        eqit_secure Label priv RR2 b1 true l t (k2 a)) ->
        eqit_secure Label priv RR2 b1 true l t (Vis e k2).
Proof.
  intros. step. cbn. unpriv_ind. unstep. apply H1.
Qed.

Lemma eqit_secure_public_Vis :  forall (E : Type -> Type) (R1 R2 : Type) (Label : Preorder) (priv : forall x : Type, E x -> L)
    (l : L) (b1 b2 : bool) (RR : R1 -> R2 -> Prop) (A : Type)
    (e : E A) (k1: A -> itree E R1) (k2 : A -> itree E R2),
    leq (priv A e) l ->
    (eqit_secure Label priv RR b1 b2 l (Vis e k1) (Vis e k2) <->
    forall a, eqit_secure Label priv RR b1 b2 l (k1 a) (k2 a)).
Proof.
  split; intros.
  - sinv H0; ddestruction; subst; try contradiction; apply H2.
  - step. constructor; auto. 
Qed.

Lemma eqit_secure_trans_aux1:
  forall (E : Type -> Type) (R3 R1 : Type) (Label : Preorder)
    (priv : forall x : Type, E x -> L) (l : L) (b2 : bool) (R2 : Type)
    (RR1 : R1 -> R2 -> Prop) (RR2 : R2 -> R3 -> Prop) (r : itree E R1 -> itree E R3 -> Prop)
    (r0 : R3) (t4 : itree E R2),
    secure_eqitF Label priv RR2 true b2 l
                 (eqit_secure Label priv RR2 true b2 l) (observe t4)
                 (RetF r0) ->
    forall t : itree E R1,
      eqit_secure Label priv RR1 true b2 l t t4 ->
      secure_eqitF Label priv (rcompose RR1 RR2) true b2 l
                   r
                   (observe t) (RetF r0).
Proof.
  intros E R3 R1 Label priv l b2 R2 RR1 RR2 r r0 t4 Ht23 t H.
  step in H. cbn in H.
  remember (RetF r0) as x.
  hinduction Ht23 before E; intros; inv_e Heqx; auto.
  - remember (RetF r1) as y.
    hinduction H0 before E; intros; inv_e Heqy; eauto 4 with itree.
    rewrite itree_eta'. unpriv_ind. cbn. eapply H0; eauto.
  - eapply IHHt23; eauto.
    remember (TauF t1) as y.
    hinduction H before E; intros; inv_e Heqy; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  now step in H.
  - assert (Hne : nonempty A). { eauto. } (* add the condition that lets us assume this*)
    inv_e Hne. eapply (H0 a); eauto.
    remember (VisF e k1) as y.
    hinduction H1 before E; intros; inv_e Heqy; ddestruction; subst;
    try contradiction; try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  rewrite itree_eta' at 1. now unstep. 
Qed.

Lemma eqit_secure_trans_aux2:
  forall (E : Type -> Type) (R3 R1 : Type) (Label : Preorder)
    (priv : forall x : Type, E x -> L) (l : L) (b2 : bool) (R2 : Type)
    (RR1 : R1 -> R2 -> Prop) (RR2 : R2 -> R3 -> Prop) (r : itree E R1 -> itree E R3 -> Prop)
    (X : Type) (e0 : E X) (k : X -> itree E R3) (t4 : itree E R2),
    leq (priv X e0) l ->
    secure_eqitF Label priv RR2 true b2 l
                 (eqit_secure Label priv RR2 true b2 l) (observe t4)
                 (VisF e0 k) ->
    (forall (t1 : itree E R1) (t2 : itree E R2) (t3 : itree E R3),
        eqit_secure Label priv RR1 true b2 l t1 t2 ->
        eqit_secure Label priv RR2 true b2 l t2 t3 -> r t1 t3) ->
    forall t : itree E R1,
      eqit_secure Label priv RR1 true b2 l t t4 ->
      secure_eqitF Label priv (rcompose RR1 RR2) true b2 l
                   r
                   (observe t) (VisF e0 k).
Proof.
  intros E R3 R1 Label priv l b2 R2 RR1 RR2 r X e0 k t4 He0 Ht23 CIH0 t Ht.
  step in Ht. cbn in Ht. remember (VisF e0 k) as x.
  hinduction Ht23 before E; intros; inv_e Heqx;
  ddestruction; subst; try contradiction; eauto.
  - eapply IHHt23; eauto. clear IHHt23. remember (TauF t1) as y.
    hinduction Ht before E; intros; inv_e Heqy; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  now step in H.
  -  remember (VisF e0 k1) as y.
    hinduction Ht before E; intros; inv_e Heqy;
    ddestruction; subst; try contradiction; eauto 4 with itree.
    +  constructor; auto. intros. eapply CIH0. apply H. apply H0.
    + rewrite itree_eta'. unpriv_ind. eapply H0; eauto.
  - assert (nonempty A); eauto. inv_e H1. eapply H0; eauto.
    Unshelve. all : auto. clear H0. rewrite H2 in H.
    remember (VisF e k1) as y.
    hinduction Ht before E; intros; inv_e Heqy; ddestruction; subst;
    try contradiction; try contra_size; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  rewrite itree_eta' at 1. now unstep. 

Qed.


Lemma secret_halt_trans_1 : forall E Label priv l b1 b2 (R1 R2 R3 A : Type) (RR1 : R1 -> R2 -> Prop)
            (RR2 : R2 -> R3 -> Prop) t1 (e : E A) k t3,
    (~ leq (priv A e) l ) ->
    empty A ->
    eqit_secure Label priv RR1 b1 b2 l t1 (Vis e k) ->
    eqit_secure Label priv RR2 b1 b2 l (Vis e k) t3 ->
    eqit_secure Label priv (rcompose RR1 RR2) b1 b2 l t1 t3.
Proof.
  intros E Label priv l b1 b2 R1 R2 R3 A RR1 RR2 t1 e k t3 He HA.
  generalize dependent t3. generalize dependent t1.
  icoinduction c CIH. intros t1 t3 Ht1 Ht3.
  step in Ht1. step in Ht3. cbn in *.
  remember (VisF e k) as x.
  hinduction Ht1 before c; intros; inv_e Heqx; ddestruction; subst;
  try contradiction; try contra_size; eauto 4 with itree.
  -  inv_e Ht3; ddestruction; subst; try contradiction; try contra_size.
    + constructor. apply CIH; auto. step. auto.
    + unpriv_co; auto. apply CIH; auto. step. rewrite H0 in H2. apply H2.
    +  constructor. apply CIH; auto.
    +  destruct (classic_empty B).
      * unpriv_halt. apply CIH; auto with itree. step.
        cbn. unpriv_halt.
      * unpriv_co. apply CIH; auto. apply H1.
    +  unpriv_halt. apply CIH; auto. step.
      cbn. unpriv_halt. contra_size.
  -   inv_e Ht3; ddestruction; subst; try contradiction; try contra_size.
    + unpriv_halt. apply CIH; auto.
      * step. cbn. unpriv_halt.
      * step. auto.
    + unpriv_halt. apply CIH; auto.
      * step. cbn. unpriv_halt.
      * step. auto. rewrite H0 in H2. apply H2.
    +  unpriv_halt. apply CIH; auto.
      step. cbn. unpriv_halt.
    +  unpriv_halt. apply CIH.
      * step. cbn. unpriv_halt.
      * apply H1.
    + unpriv_halt. contra_size.
  -  inv_e Ht3; ddestruction; subst; try contradiction; try contra_size;
    destruct (classic_empty A0).
    + unpriv_halt. apply CIH; auto.
      * step. cbn. unpriv_halt. contra_size.
      * step. auto.
    + unpriv_co. apply CIH; auto; try apply H.
      step. auto.
    + unpriv_halt. apply CIH; auto.
      * step. cbn. unpriv_halt. contra_size.
      * step. rewrite H0 in H2. apply H2.
    + unpriv_co. apply CIH. apply H. rewrite H0 in H2.
      step. apply H2.
    +  unpriv_halt. apply CIH; auto. step.
      cbn. unpriv_halt. contra_size.
    +  unpriv_co. apply CIH; auto. apply H.
    + unpriv_halt. apply CIH; try apply H1.
      step. cbn. unpriv_halt. contra_size.
    +  destruct (classic_empty B).
      * unpriv_halt. apply CIH; auto. apply H.
        step. cbn. unpriv_halt.
      * unpriv_co. apply CIH; eauto. apply H. apply H1.
    +  unpriv_halt. contra_size.
    +  unpriv_halt. apply CIH; auto. apply H.
      step. cbn. unpriv_halt. contra_size.
Qed.

Lemma secret_halt_trans_2 :  forall E Label priv l b1 b2 (R1 R2 R3 A : Type) (RR1 : R1 -> R2 -> Prop)
            (RR2 : R2 -> R3 -> Prop) (e : E A) k t2 t3,
    (~ leq (priv A e) l ) ->
    empty A ->
    eqit_secure Label priv RR1 b1 b2 l (Vis e k) t2 ->
    eqit_secure Label priv RR2 b1 b2 l t2 t3 ->
    eqit_secure Label priv (rcompose RR1 RR2) b1 b2 l (Vis e k) t3.
Proof.
  intros E Label priv l b1 b2 R1 R2 R3 A RR1 RR2 e k t2 t3 He HA.
  generalize dependent t3. generalize dependent t2.
  icoinduction c CIH. intros t2 t3 Ht2 Ht23.
  step in Ht2. step in Ht23. cbn in *.
  hinduction Ht23 before c; intros; eauto 4 with itree.
  - inv_e Ht2. ddestruction; subst. contra_size.
  - unpriv_halt. eapply CIH; eauto.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;   eauto.
    step. auto.
  - eapply IHHt23; eauto.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
    step in H0. auto.
  -
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
  - unpriv_halt.   inv_e SIZECHECK. eapply CIH; try apply H.
    Unshelve. all : auto.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
    + step. apply H2.
    + apply H1.
  -  unpriv_halt. eapply CIH; try apply H.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
    step. auto.
  -  unpriv_halt. inv_e SIZECHECK1. inv_e SIZECHECK2. eapply CIH; try apply H.
    Unshelve. all : auto.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
    + step. apply H2.
    + apply H1.
  - inv_e SIZECHECK.  eapply H0; eauto. Unshelve. all : auto.
    inv_e Ht2; ddestruction; subst; try contra_size; try contradiction;  eauto.
    rewrite itree_eta' at 1. now unstep.
  - unpriv_halt. eapply CIH; eauto. step. apply Ht2.
    step. apply H.
  -  unpriv_halt. eapply CIH; eauto. step. auto.
  - unpriv_halt. contra_size.
  - unpriv_halt. eapply CIH with (t2 := Vis e1 k1); eauto.
    + step. auto.
    + apply H.
  - unpriv_halt. contra_size.
Qed.

Lemma eqit_secure_RR_imp : forall E (b1 b2 : bool) R1 R2 (RR1 RR2 : R1 -> R2 -> Prop) Label priv l
                (t1 : itree E R1) (t2 : itree E R2),
    (forall x y, RR1 x y -> RR2 x y) ->
    eqit_secure Label priv RR1 b1 b2 l t1 t2 ->
    eqit_secure Label priv RR2 b1 b2 l t1 t2.
Proof.
  intros. generalize dependent t2. revert t1.
  icoinduction c CIH. intros t1 t2 Ht12.
  step in Ht12. cbn in *.
  hinduction Ht12 before c; intros; eauto;
  try ( constructor; auto; intros; eapply CIH; eauto; fail);
  try ( unpriv_co; intros; eapply CIH; eauto; apply H0; fail).
   constructor; auto. intros. eapply CIH; eauto. apply H0.
  -  unpriv_halt. eapply CIH; eauto. apply H0.
  -  unpriv_halt. eapply CIH; eauto. apply H0.
Qed.

Lemma secret_halt_trans_3 :  forall E Label priv l b1 b2 (R1 R2 R3 A : Type) (RR1 : R1 -> R2 -> Prop)
            (RR2 : R2 -> R3 -> Prop)  t1 t2 (e : E A) k,
    (~ leq (priv A e) l ) ->
    empty A ->
    eqit_secure Label priv RR1 b1 b2 l t1 t2 ->
    eqit_secure Label priv RR2 b1 b2 l t2 (Vis e k) ->
    eqit_secure Label priv (rcompose RR1 RR2) b1 b2 l t1 (Vis e k).
Proof.
  intros. apply eqit_secure_sym in H1. apply eqit_secure_sym in H2.
  apply eqit_secure_sym. eapply secret_halt_trans_2 in H1; eauto.
  eapply eqit_secure_RR_imp; eauto.
  intros. inv_e H3. econstructor; eauto.
Qed.

Lemma eqit_secure_trans : forall E Label priv l b1 b2 (R1 R2 R3 : Type) (RR1 : R1 -> R2 -> Prop)
            (RR2 : R2 -> R3 -> Prop) (t1 : itree E R1) (t2 : itree E R2) (t3 : itree E R3),
    eqit_secure Label priv RR1 b1 b2 l t1 t2 ->
    eqit_secure Label priv RR2 b1 b2 l t2 t3 ->
    eqit_secure Label priv (rcompose RR1 RR2) b1 b2 l t1 t3.
Proof.
  intros E Label priv l b1 b2 R1 R2 R3 RR1 RR2.
  icoinduction c CIH0. intros t1 t2 t3 Ht12 Ht23.
  step in Ht12. step in Ht23. 
  hinduction Ht12 before E; intros; auto with itree.
  - remember (RetF r2) as x.
    hinduction Ht23 before E; intros; inv_e Heqx; eauto 4 with itree.
    rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
  -  genobs t4 ot4.
    assert ( (exists t5, ot4 = TauF t5) \/ (forall t5, ot4 <> TauF t5) ).
    { destruct ot4; eauto; right; intros; discriminate. }
    destruct H0 as [ [t5 Ht4] | Ht4].
    + subst. rewrite Ht4. rewrite Ht4 in Ht23. constructor.
      eapply CIH0; eauto. eapply eqit_secure_TauLR. step.
      auto.
    + destruct ot4; try (exfalso; eapply Ht4;  eauto; fail  ).
      * inv_e Ht23. inv_e CHECK. rewrite itree_eta' at 1.
        assert (eqit_secure Label priv (rcompose RR1 RR2) true b2 l (Tau t0) (Ret r)  ).
        { step. cbn. rewrite itree_eta' at 1. eapply eqit_secure_trans_aux1; eauto.
          step. constructor; auto. now unstep. }
        rewrite itree_eta'. 
        now step. 
      * destruct (classic (leq (priv _ e) l ) ).
        -- inv_e Ht23; ddestruction; subst; try contradiction.
           constructor; auto. inv_e CHECK. 
           eapply eqit_secure_trans_aux2; eauto.
        -- destruct (classic_empty X).
           ++ rewrite itree_eta'. rewrite itree_eta' at 1.
              step. 
              eapply secret_halt_trans_3 with (t2 := Tau t3); eauto.
              ** now step; constructor.
              ** now step.
           ++ unpriv_co. eapply CIH0; eauto.
              assert (eqit_secure Label priv RR2 b1 b2 l (Tau t3) (Vis e k)).
              step. auto. eapply eqit_secure_TauLVisR; eauto.
  - apply IHHt12; auto.
    remember (TauF t0) as y.
    hinduction Ht23 before E; intros; inv_e Heqy; eauto 4 with itree.
    +  constructor; auto. now unstep. 
    +  unpriv_ind. now unstep. 
    +  now step in H.
  -  remember (VisF e k2) as x.
    hinduction Ht23 before E; intros; inv_e Heqx; ddestruction; subst;
    try contradiction; eauto 4 with itree.
    +  constructor; auto. intros. eapply CIH0; eauto; try apply H0.
      apply H.
    + rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
  -  remember (TauF t0) as x.
    hinduction Ht23 before E; intros; inv_e Heqx; auto.
    +  unpriv_co. eapply CIH0; try apply H0.
      auto.
    + destruct ot2.
      * clear IHHt23. rewrite itree_eta'. unpriv_ind.
        remember (k1 a) as t. specialize (H a). setoid_rewrite <- Heqt in H.
        clear Heqt a k1. cbn. inv_e CHECK. eapply eqit_secure_trans_aux1; eauto.
      * unpriv_co. eapply CIH0; try apply H.
        clear IHHt23. remember (TauF t) as y.
        step.
        hinduction Ht23 before E; intros; inv_e Heqy; eauto 4 with itree.
        --  constructor; auto. now unstep. 
        --  unpriv_ind. now unstep. 
        -- now step in H.
      * destruct (classic (leq (priv _ e0) l ) ).
        -- rewrite itree_eta'. unpriv_ind. cbn.
           clear IHHt23. remember (k1 a) as t. specialize (H a). setoid_rewrite <- Heqt in H.
           clear Heqt a k1. inv_e CHECK. eapply eqit_secure_trans_aux2; eauto.
        -- destruct (classic_empty X).
           ++ rewrite itree_eta'. unpriv_ind. step. 
              eapply secret_halt_trans_3; eauto. apply H.
              now step. 
           ++ unpriv_co. eapply CIH0. apply H.
              clear IHHt23. step. remember (VisF e0 k) as y.
              hinduction Ht23 before E; intros; inv_e Heqy;
                ddestruction; subst; try contradiction; try contra_size; eauto 4 with itree.
              **  constructor; auto. now unstep. 
              ** unpriv_ind.  now unstep. 
              **  rewrite itree_eta' at 1. now unstep. 
    + constructor; auto. eapply IHHt23; eauto.
    +  unpriv_co. eapply CIH0; try apply H0. apply H.
    + rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
    + unpriv_halt.  eapply CIH0; eauto. apply H0.
  - 
    genobs_clear t3 ot3.
    assert (Hne : nonempty A); eauto. inv_e Hne.
    assert ( (exists t4, ot3 = TauF t4) \/ (forall t4, ot3 <> TauF t4) ).
    { destruct ot3; eauto; right; intros; discriminate. }
    destruct H0 as [ [t4 Ht3] | Ht3].
    + subst. constructor. eapply CIH0; try apply H.
      Unshelve. all: auto.
      eapply eqit_secure_TauRVisL; eauto. step. auto.
    +
      destruct ot3; try (exfalso; eapply Ht4;  eauto; fail  ).
      * inv_e Ht23; inv_e CHECK. ddestruction. clear CIH0.
        constructor; auto. rewrite H4. eapply eqit_secure_trans_aux1; try apply H.
        rewrite <- H4. apply H1. Unshelve. auto.
      * constructor. eapply CIH0; try apply H.
        eapply eqit_secure_TauRVisL; eauto. step. auto.
      * destruct (classic (leq (priv _ e0) l ) ).
        -- inv_e Ht23; ddestruction; subst; try contradiction.
           constructor; auto. rewrite H5. inv_e CHECK. 
           eapply eqit_secure_trans_aux2; intros; try apply H; eauto.
           rewrite <- H5. apply H2. Unshelve. all : auto.
        -- destruct (classic_empty X).
           ++ rewrite itree_eta'. rewrite itree_eta' at 1. step. 
              eapply secret_halt_trans_3 with (t2 := Vis e k2); eauto.
              ** step. cbn. unpriv_co.
              ** now step. 
           ++ unpriv_co. eapply CIH0; try apply H.
              Unshelve. all : auto.
              assert (eqit_secure Label priv RR2 b1 b2 l (Vis e k2) (Vis e0 k) ).
              step. auto. eapply eqit_secure_VisLR; eauto.
  -  remember (VisF e2 k2) as x.
    hinduction Ht23 before E; intros; inv_e Heqx; try contradiction;
    try contra_size;
    ddestruction; subst; auto.
    + constructor; auto. eapply IHHt23; eauto.
    +  unpriv_co. eapply CIH0; try apply H0. apply H.
    +  assert (Hne : nonempty B); eauto. inv_e Hne.
      unpriv_co. eapply CIH0; eauto; try eapply H0. apply H.
      Unshelve. auto.
    +  assert (Hne : nonempty B0); eauto. inv_e Hne.
      unpriv_co. eapply CIH0; try apply H0. apply H.
      Unshelve. auto.
    + genobs t2 ot2. destruct ot2.
      * assert (Hne : nonempty B); eauto. inv_e Hne.
        rewrite itree_eta'. unpriv_ind. inv_e CHECK. 
        eapply eqit_secure_trans_aux1; try apply H1; eauto.
        Unshelve. auto.
      * assert (Hne : nonempty B); eauto. inv_e Hne.
        unpriv_co. eapply CIH0; try apply H1. Unshelve. all : auto.
        clear H0. specialize (H a). step. genobs (k2 a) ok2.
        clear Heqok2 H1 k2.
        remember (TauF t) as y.
        hinduction H before E; intros; inv_e Heqy; auto.
        -- constructor; auto.  now unstep. 
        -- apply secEqTauL; eauto. 
        -- unpriv_ind. now unstep. 
        -- unpriv_ind. eapply H0 with (c:=c); eauto. 
        --  rewrite itree_eta' at 1. now unstep. 
      * inv_e SIZECHECK2.
        destruct (classic (leq (priv _ e) l ) ).
        -- rewrite itree_eta'. unpriv_ind. inv_e CHECK. 
           eapply eqit_secure_trans_aux2; try apply H1; eauto. Unshelve. all : auto.
        -- destruct (classic_empty X).
           ++ unpriv_halt. eapply CIH0; eauto. apply H1.
              step. apply H. Unshelve. auto.
           ++ unpriv_co. eapply CIH0; try apply H1.
              Unshelve. all : auto.
              clear H0. step. remember (VisF e k) as y.
              specialize (H a). clear Heqot2. genobs (k2 a) ok2.
              clear Heqok2.
              hinduction H before E; intros; inv_e Heqy;
                ddestruction; subst; try contradiction; try contra_size.
              **  constructor; auto. 
                  eapply IHsecure_eqitF. 
                  13: exact H1. all: eauto.
              **  constructor; auto. now unstep.
              ** unpriv_ind.  now unstep.
              ** apply EqVisUnPrivLInd; auto. 
                  intro. eapply H0. 
                  13: exact H1. all: eauto. 
              ** eauto 4 with itree.   
              **  rewrite itree_eta' at 1. now unstep.
    + rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
    +  inv_e SIZECHECK2. unpriv_halt. eapply CIH0; eauto. apply H0.
      apply H. Unshelve. auto.
  - remember (VisF e k2) as x. hinduction Ht23 before E; intros; inv_e Heqx;
    ddestruction; subst; try contradiction; try contra_size;  auto.
    + constructor; auto. eapply IHHt23; eauto.
    + constructor; auto.  assert (Hne : nonempty A0); eauto. inv_e Hne. eapply H1; eauto.
      now unstep. Unshelve. auto.
    + unpriv_ind. assert (Hne : nonempty A0); eauto. inv_e Hne. eapply H1; eauto.
       now unstep. Unshelve. auto.
    + assert (Hne : nonempty A0). { eauto. } inv_e Hne. eauto. Unshelve.  auto.
    + unpriv_ind. eauto.
    +  rewrite itree_eta'. step. 
      inv_e SIZECHECK0.
      eapply secret_halt_trans_3 with (t2 := k0 a); eauto.
      * step. apply H0.
      * apply H.
  - 
    remember (TauF t0) as y.
    hinduction Ht23 before E; intros; inv_e Heqy; subst; eauto 4 with itree. 
    + clear IHHt23. rewrite itree_eta'. rewrite itree_eta' at 1.
      step. 
      eapply secret_halt_trans_2; eauto. step. auto.
    + unpriv_halt. eapply CIH0; eauto. apply H.
    + rewrite itree_eta' at 1. unpriv_ind. eapply H0; eauto.
    + unpriv_halt. contra_size.
  - 
    inv_e Ht23; ddestruction; subst; try contra_size; try contradiction.
    + constructor. eapply CIH0; eauto. step. auto.
    + unpriv_co. eapply CIH0; eauto. rewrite H0 in H2.
      step. apply H2.
    +  constructor. eapply CIH0; eauto.
    +  destruct (classic_empty B).
      * unpriv_halt. eapply CIH0; eauto. step. cbn. unpriv_halt.
      * unpriv_co. eapply CIH0; eauto. apply H1.
    +  unpriv_halt. eapply CIH0; eauto.
      step. cbn. unpriv_halt. contra_size.
 -  rewrite itree_eta' at 1. step.
   eapply secret_halt_trans_2 with (t2 := Vis e2 k2); eauto.
   + step. cbn. unpriv_halt.
   + step. auto.
 -  destruct (classic_empty A).
   + inv_e Ht23; ddestruction; subst; try contradiction; try contra_size.
     * unpriv_halt. eapply CIH0 with (t2 := Vis e2 k2); eauto.
       -- step. cbn. unpriv_halt. contra_size.
       -- step. auto.
     * unpriv_halt. rewrite H1 in H3. eapply CIH0 with (t2 := Vis e2 k2); eauto.
       -- step. cbn. unpriv_halt. contra_size.
       -- step. apply H3.
     * unpriv_halt.  eapply CIH0; eauto.
       step. cbn. unpriv_halt. contra_size.
     * unpriv_halt.  eapply CIH0 with (t2 := Vis e2 k2); eauto.
       -- step. cbn. unpriv_halt. contra_size.
       -- apply H2.
     * unpriv_halt. contra_size.
   + destruct (observe t3).
     * inv_e Ht23; ddestruction; subst; try contra_size; try contradiction.
     * unpriv_co. eapply CIH0; eauto. apply H.
       inv_e Ht23; ddestruction; subst; try contra_size; try contradiction.
       step. auto.  auto.
     * destruct (classic (leq (priv _ e) l ) ).
       { inv_e Ht23; ddestruction; subst; try contra_size; try contradiction. }
       destruct (classic_empty X).
       -- unpriv_halt. eapply CIH0; eauto. apply H. step. auto.
       -- unpriv_co. eapply CIH0; eauto. apply H.
          inv_e Ht23; ddestruction; subst; try contra_size; try contradiction.
          ++ step. apply H5.
          ++  apply H4.
Qed.


Lemma eqit_itree_eqit_secure : forall E Label priv l R1 R2 RR (t1 t1': itree E R1) (t2 : itree E R2),
    t1 ≅ t1' -> eqit_secure Label priv RR false false l t1 t2 ->
    eqit_secure Label priv RR false false l t1' t2.
Proof.
  intros E Label priv l R1 R2 RR. coinduction c CIH.
  intros t1 t1' t2 Heq Hsec. icbn. 
  step in Heq. step in Hsec. 
  inv_e Heq.
  - rewrite <- H0 in Hsec. rewrite itree_eta' at 1. 
    remember (RetF r2) as x. clear H H0.
    hinduction Hsec before E; intros; inv_e Heqx; eauto 4 with itree.
  -  genobs t2 ot2.
    assert ( (exists t3, ot2 = TauF t3) \/ (forall t3, ot2 <> TauF t3) ).
    { destruct ot2; eauto; right; intros; discriminate. }
    destruct H1 as [ [t3 Ht2] | Ht2].
    + subst. rewrite Ht2. rewrite Ht2 in Hsec. constructor.
      eapply CIH; eauto. rewrite <- H0 in Hsec. inv_e Hsec.
      assumption. 
    + destruct ot2; try (exfalso; eapply Ht2;  eauto; fail  ).
      * rewrite <- H0 in Hsec. inv_e Hsec.
      * rewrite <- H0 in Hsec. inv_e Hsec; ddestruction; subst.
        --  unpriv_co. eapply CIH; eauto. apply H3.
        --  unpriv_halt. eapply CIH; eauto.
  - rewrite <- H0 in Hsec. inv_e Hsec; ddestruction; subst; try contradiction; try contra_size.
    +  constructor; auto. intros. eapply CIH; try apply REL. apply H2.
    +  unpriv_co. eapply CIH; try apply REL. apply H2.
    +  unpriv_co. eapply CIH; try apply REL. apply H2.
    +  unpriv_halt. eapply CIH; try apply H2. step. constructor. auto.
    +  unpriv_halt. eapply CIH with (t1 := Vis e k1); try apply H2.
      step. constructor. auto.
    +  unpriv_halt. eapply CIH; try apply REL. eauto 4 with itree. apply H2.
Qed.

Lemma eqit_secure_eq_trans : forall E R b1 b2 Label priv l (t1 t2 t3 : itree E R),
    eqit_secure Label priv eq b1 b2 l t1 t2 ->
    eqit_secure Label priv eq b1 b2 l t2 t3 ->
    eqit_secure Label priv eq b1 b2 l t1 t3.
Proof.
  intros. apply eqit_secure_RR_imp with (RR1 := rcompose eq eq).
  { intros. now inv_e H1. }
  eapply eqit_secure_trans; eauto.
Qed.

Lemma eqit_secure_anything : forall E R1 b Label priv l
                      (t1 : itree E R1) t2,
    eqit_secure Label priv eq b b l t1 t2 ->
    eqit_secure Label priv eq b b l t1 t1.
Proof.
  intros.
  eapply eqit_secure_eq_trans; eauto.
  apply eqit_secure_sym. eapply eqit_secure_RR_imp; eauto.
Qed.


Global Instance proper_eqit_secure_eqit {E} {R1 R2 : Type} {b} {RR : R1 -> R2 -> Prop} {Label priv l} :
       Proper (eqit eq b b ==> eqit eq b b ==> iff) (@eqit_secure E R1 R2 Label priv RR b b l).
Proof.
  repeat intro. destruct b; split; intros.
  - eapply eutt_secure_eqit_secure; eauto.
    apply eqit_secure_sym. eapply eutt_secure_eqit_secure; eauto.
    apply eqit_secure_sym. auto.
  - assert (x ≈ y); auto. assert (x0 ≈ y0); auto.
    symmetry in H2.
    eapply eutt_secure_eqit_secure; eauto.
    symmetry in H3. apply eqit_secure_sym.
    eapply eutt_secure_eqit_secure; eauto.
    apply eqit_secure_sym. auto.
  - eapply eqit_itree_eqit_secure; eauto.
    apply eqit_secure_sym. eapply eqit_itree_eqit_secure; eauto.
    apply eqit_secure_sym. auto.
  - assert (x ≅ y); auto. assert (x0 ≅ y0); auto.
    symmetry in H2. symmetry in H3.
    eapply eqit_itree_eqit_secure; eauto.
    apply eqit_secure_sym. eapply eqit_itree_eqit_secure; eauto.
    apply eqit_secure_sym. auto.
Qed.

Global Instance proper_eqit_secure_eqit_secure
       {E} {b} {R1 R2 : Type} {RR : R1 -> R2 -> Prop} {Label priv l} :
  Proper (eqit_secure Label priv eq b b l ==> eqit_secure Label priv eq b b l ==> iff)
         (@eqit_secure E R1 R2 Label priv RR b b l).
Proof.
  repeat intro; split; intros.
  - eapply eqit_secure_RR_imp with (RR1 := rcompose RR eq); eauto.
    { intros. now inv_e H2. }
    eapply eqit_secure_trans; eauto.
    apply eqit_secure_sym.
    eapply eqit_secure_RR_imp with (RR1 := rcompose (Basics.flip RR) eq); eauto.
    { intros. now inv_e H2. }
    eapply eqit_secure_trans; eauto. apply eqit_secure_sym. auto.
  - assert (eqit_secure Label priv eq b b l y0 x0).
    { apply eqit_secure_sym. eapply eqit_secure_RR_imp; eauto. }
    eapply eqit_secure_RR_imp with (RR1 := rcompose RR eq).
    { intros. now inv_e H3. }
    eapply eqit_secure_trans; eauto.
    assert (eqit_secure Label priv eq b b l y x).
    { apply eqit_secure_sym. eapply eqit_secure_RR_imp; eauto. }
    eapply eqit_secure_RR_imp with (RR1 := rcompose eq RR).
    { intros. now inv_e H4. }
    eapply eqit_secure_trans; eauto.
Qed.




(* Lemma tau_secure_eqit_mon : forall E R1 R2 Label priv l RR (t1 : itree E R1) (t2 : itree E R2)
    (c : Chain (secure_eqit_mon Label priv RR true true l)), 
    secure_eqit_mon Label priv RR true true l (elem c) (Tau t1) t2 -> secure_eqit_mon Label priv RR true true l (elem c) t1 t2.
Proof.
  intros E R1 R2 Label priv l RR.  intros t1 t2 c Hsec.
  icbn; icbn in Hsec; cbn in *. remember (TauF t1) as x.
  hinduction Hsec before priv; intros; inversion Heqx; subst; eauto 4 with itree.
  - constructor; auto. now unstep. 
  - unpriv_ind. now unstep. 
  - now step in H.
Qed. *)


(* #[global] Instance eutt_secure_secure_eqit_mon {E : Type -> Type} {R1 R2 : Type} {RR : R1 -> R2 -> Prop} {Label priv l} 
    (c : Chain (secure_eqit_mon Label priv RR true true l)): 
    Proper (@eq_itree E _ _ eq ==> eq ==> Basics.flip Basics.impl)
     (elem c).
Proof.
  do 5 red. tower induction; subst. 
  clear c. intros c. intros CIH t1 t1' Heutt t2 _ <- Hsec. 
  step in Heutt. icbn; icbn in Hsec.  
  hinduction Heutt before E; intros; subst; auto with itree.
  (* - remember (RetF r2) as x. hinduction Hsec before E; intros; try inv_e Heqx; auto with itree.
    + constructor; auto. eapply IHHsec; eauto.
    + unpriv_ind. eapply H0; eauto. *)
  - genobs t2 ot2. clear Heqot2. 
    assert (Ht2 : (exists m3, ot2 = TauF m3) \/ (forall m3, ot2 <> TauF m3) ).
    { destruct ot2; eauto; right; repeat intro; discriminate. }
    (* because of the extra inductive cases this is not enough *)
    destruct Ht2 as [ [m3 Hm3] | Ht2 ].
    + subst.  constructor. eapply CIH; eauto. *)
