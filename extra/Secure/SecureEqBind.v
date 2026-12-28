From Stdlib Require Import Morphisms.
From Coinduction Require Import all. 

From ITree Require Import
     Axioms
     Basics.Pointwise
     ITree
     ITreeFacts.

From ITree.Extra Require Import
    
     Secure.SecureEqHalt
     Secure.SecureEqProper
     Secure.SecureEqEuttHalt
.

Import Monads.
Import MonadNotation.
#[local] Open Scope monad_scope.

Section SecureBind.

Context (b1 b2 : bool) {E : Type -> Type}.
Context (Label : Preorder) (priv : forall A, E A -> L) (l : L).

(** All instances of [secure_eqit_mon b1 b2 Label priv _ l] in parallel. *)
Definition secure_eqitR_mon :
  mon (forall R1 R2, (R1 -> R2 -> Prop) -> itree E R1 -> itree E R2 -> Prop) :=
  pointwise3 (fun R1 R2 RR => secure_eqit_mon b1 b2 Label priv RR l).

#[global] Instance eq_itree_proper_secureR (c : Chain secure_eqitR_mon)
  {R1 R2} (RR : R1 -> R2 -> Prop) :
  Proper (eq_itree eq ==> eq_itree eq ==> iff) (elem c _ _ RR).
Proof.
  destruct (pointwise3_proj (fun R1 R2 RR => secure_eqit_mon b1 b2 Label priv RR l)
    c R1 R2 RR) as [c' H].
  intros t1 t1' H1 t2 t2' H2.
  etransitivity; [symmetry; apply (H t1 t2) |].
  etransitivity; [| apply (H t1' t2')].
  now apply eq_itree_proper_secureChain.
Qed.

(** The most general bind lemma: both the first computations and the
  continuations need only be related by the chain. *)
Lemma secure_eqit_bind_elem (c : Chain secure_eqitR_mon) :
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
    change (secure_eqitF b1 b2 Label priv RR l (elem c _ _ RR) (observe t1) (observe t2)) in Ht.
    change (secure_eqitF b1 b2 Label priv RS l (elem c _ _ RS)
      (observe (ITree.bind t1 k1)) (observe (ITree.bind t2 k2))).
    rewrite !observe_bind.
    induction Ht; cbn; try rewrite <- observe_bind.
    + now apply Hk.
    + constructor. eapply IH; eauto.
    + constructor; [assumption |]. rewrite observe_bind. exact IHHt.
    + constructor; [assumption |]. rewrite observe_bind. exact IHHt.
    + constructor; [assumption |]. intros. eapply IH; eauto.
    + apply EqVisUnPrivTauLCo; [assumption .. |]. intros. eapply IH; eauto.
    + apply EqVisUnPrivTauRCo; [assumption .. |]. intros. eapply IH; eauto.
    + apply EqVisUnPrivVisCo; [assumption .. |]. intros. eapply IH; eauto.
    + apply EqVisUnPrivLInd; [assumption .. |]. intros. rewrite !observe_bind. apply H0.
    + apply EqVisUnPrivRInd; [assumption .. |]. intros. rewrite !observe_bind. apply H0.
    (* Halting events *)
    + apply EqVisUnprivHaltLTauR; [assumption .. |].
      rewrite <- bind_vis. eapply IH; eauto.
    + apply EqVisUnprivHaltRTauL; [assumption .. |].
      rewrite <- bind_vis. eapply IH; eauto.
    + apply EqVisUnprivHaltLVisR; [assumption .. |]. intros.
      rewrite <- bind_vis. eapply IH; eauto.
    + apply EqVisUnprivHaltRVisL; [assumption .. |]. intros.
      rewrite <- bind_vis. eapply IH; eauto.
Qed.

End SecureBind.

(** Specialization of [secure_eqit_bind_elem] to coinduction on a single [RS]. *)
Lemma secure_eqit_bind_elem_k :
  forall b1 b2 {E R1 R2 S1 S2} (RR : R1 -> R2 -> Prop) (RS : S1 -> S2 -> Prop)
    (Lab : Preorder) (pr : forall A, E A -> L) (lev : L)
    (c : Chain (secure_eqit_mon b1 b2 Lab pr RS lev))
    (t1 : itree E R1) (t2 : itree E R2)
    (k1 : R1 -> itree E S1) (k2 : R2 -> itree E S2),
    eqit_secure b1 b2 Lab pr RR lev t1 t2 ->
    (forall r1 r2, RR r1 r2 -> elem c (k1 r1) (k2 r2)) ->
    elem c (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  intros * Ht Hk.
  pose (b := fun R1 R2 (RR : R1 -> R2 -> Prop) => secure_eqit_mon b1 b2 Lab pr RR lev).
  destruct (pointwise3_lift b S1 S2 RS c) as [c' H].
  apply H. apply (secure_eqit_bind_elem _ _ _ _ _ c' RR).
  - apply (gfp_chain c'). now apply (pointwise3_gfp b R1 R2 RR t1 t2).
  - intros. apply H. auto.
Qed.

(** When the first computations are related at the same [RR] as the whole
  computations, they need only be related by the chain, so this
  applies to a coinduction hypothesis. *)
Lemma secure_eqit_bind_elem_same :
  forall b1 b2 {E R1 R2} (RR : R1 -> R2 -> Prop)
    (Lab : Preorder) (pr : forall A, E A -> L) (lev : L)
    (c : Chain (secure_eqit_mon b1 b2 Lab pr RR lev))
    (t1 : itree E R1) (t2 : itree E R2) k1 k2,
    elem c t1 t2 ->
    (forall r1 r2, RR r1 r2 -> elem c (k1 r1) (k2 r2)) ->
    elem c (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  intros * Ht Hk.
  pose (b := fun R1 R2 (RR : R1 -> R2 -> Prop) => secure_eqit_mon b1 b2 Lab pr RR lev).
  destruct (pointwise3_lift b R1 R2 RR c) as [c' H].
  apply H. apply (secure_eqit_bind_elem _ _ _ _ _ c' RR).
  - now apply H.
  - intros. apply H. auto.
Qed.

Lemma secure_eqit_bind : forall b1 b2 E R1 R2 S1 S2 (RR : R1 -> R2 -> Prop) (RS : S1 -> S2 -> Prop)
                           Label priv l
    (t1 : itree E R1) (t2 : itree E R2) (k1 : R1 -> itree E S1) (k2 : R2 -> itree E S2),
    (forall r1 r2, RR r1 r2 -> eqit_secure b1 b2 Label priv RS l (k1 r1) (k2 r2) ) ->
    eqit_secure b1 b2 Label priv RR l t1 t2 ->
    eqit_secure b1 b2 Label priv RS l (ITree.bind t1 k1) (ITree.bind t2 k2).
Proof.
  intros. eapply secure_eqit_bind_elem_k; eauto.
Qed. 

Lemma iter_bind_shalt_aux1:
  forall (b1 b2 : bool) (E : Type -> Type) (B2 B1 A1 A2 : Type) (RA : A1 -> A2 -> Prop)
    (RB : B1 -> B2 -> Prop) (Label : Preorder)
    (priv : forall A : Type, E A -> L) (l : L) (body1 : A1 -> itree E (A1 + B1))
    (body2 : A2 -> itree E (A2 + B2))
    (A : Type) (e : E A) (k1 : A -> itree E (A1 + B1)) (t0 : itree E (A2 + B2)),
    ~ leq (priv A e) l ->
    empty A ->
    eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l
          (Vis e k1) t0 ->
    eqit_secure b1 b2 Label priv RB l
          (Vis e
               (fun x : A =>
                  ITree.bind (k1 x)
                             (fun lr : A1 + B1 =>
                                match lr with
                                | inl l0 => Tau (ITree.iter body1 l0)
                                | inr r0 => Ret r0
                                end)))
          (ITree.bind t0
                      (fun lr : A2 + B2 =>
                         match lr with
                         | inl l0 => Tau (ITree.iter body2 l0)
                         | inr r0 => Ret r0
                         end)).
Proof.
  intros b1 b2 E B2 B1 A1 A2 RA RB Label priv l body1 body2 A e k1 t0 SECCHECK SIZECHECK H.
  generalize dependent t0. coinduction c CIH. intros t0 Ht0.
  icbn. step in Ht0. rewrite observe_bind.   
   cbn in *. inv Ht0; inv_vis_secure; cbn;  unpriv_halt; try contra_size;
    eauto.
  all: 
  eapply CIH; eauto. 
  - now step.
  - simpobs. now step. 
  - apply H0. 
Qed.

Lemma iter_bind_shalt_aux2:
  forall (b1 b2 : bool) (E : Type -> Type) (B2 B1 A1 A2 : Type) (RA : A1 -> A2 -> Prop)
    (RB : B1 -> B2 -> Prop) (Label : Preorder)
    (priv : forall A : Type, E A -> L) (l : L) (body1 : A1 -> itree E (A1 + B1))
    (body2 : A2 -> itree E (A2 + B2))
    (A : Type) (e : E A) (t0 : itree E (A1 + B1)) (k2 : A -> itree E (A2 + B2)),
    ~ leq (priv A e) l ->
    empty A ->
    eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l t0
          (Vis e k2) ->
    eqit_secure b1 b2 Label priv RB l
          (ITree.bind t0
                      (fun lr : A1 + B1 =>
                         match lr with
                         | inl l0 => Tau (ITree.iter body1 l0)
                         | inr r0 => Ret r0
                         end))
          (Vis e
               (fun x : A =>
                  ITree.bind (k2 x)
                             (fun lr : A2 + B2 =>
                                match lr with
                                | inl l0 => Tau (ITree.iter body2 l0)
                                | inr r0 => Ret r0
                                end))).
Proof.
  intros b1 b2 E B2 B1 A1 A2 RA RB Label priv l body1 body2 A e t0 k2 SECCHECK SIZECHECK H.
  generalize dependent t0. coinduction c CIH. intros t0 Ht0.
  icbn. step in Ht0.
  rewrite observe_bind.   
   cbn in *. inv Ht0; inv_vis_secure; cbn;  unpriv_halt; try contra_size;
    eauto.
  all: 
  eapply CIH; eauto.
  - now step.
  - simpobs. now step. 
  - apply H1.
Qed.

Lemma iter_bind_aux:
  forall (b1 b2 : bool) (E : Type -> Type) (B2 B1 A1 A2 : Type) (RA : A1 -> A2 -> Prop)
    (RB : B1 -> B2 -> Prop) (Label : Preorder)
    (priv : forall A : Type, E A -> L) (l : L) (body1 : A1 -> itree E (A1 + B1))
    (body2 : A2 -> itree E (A2 + B2))
    (c : Chain (secure_eqit_mon b1 b2 Label priv RB l))
    (t1 : itree E (A1 + B1)) (t2 : itree E (A2 + B2)),
    eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l t1 t2 ->
    (forall (a1 : A1) (a2 : A2)
    , RA a1 a2 -> elem c (ITree.iter body1 a1) (ITree.iter body2 a2)) ->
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
  tower induction. intros CIH t1 t2 Ht12 Hbody. step in Ht12. 
  icbn. 
  unfold observe. cbn. 
  hinduction Ht12 before E; intros; simpobs; cbn; eauto; 
  try (unpriv_co; fail);
  try (constructor; auto;  right; eapply CIH1; eauto with itree; fail).
  - inv H; cbn; eauto with itree.
    constructor. now step; apply Hbody. 
  - constructor; auto. eapply CIH; eauto with itree.
    intros. now step; apply Hbody. 
  - constructor; auto. unfold observe at 1. cbn. eapply IHHt12; eauto with itree. 
  - constructor; auto. unfold observe at 1. cbn. eapply IHHt12; eauto with itree. 
  - constructor; auto. intro. 
    eapply CIH; intros. apply H.
    now step; apply Hbody.

  - unpriv_co. eapply CIH; intros. apply H.
      now step; apply Hbody.
  - unpriv_co. eapply CIH; intros. apply H.
      now step; apply Hbody.
  - unpriv_co. eapply CIH; intros. apply H. 
      now step; apply Hbody.
  - unpriv_ind. unfold observe at 1. cbn. eapply H0; eauto with itree.
  - unpriv_ind. unfold observe at 3. cbn. apply H0; eauto with itree.
  - unpriv_halt. do 2 step. eapply iter_bind_shalt_aux1; eauto with itree.
  - unpriv_halt. do 2 step. eapply iter_bind_shalt_aux2; eauto with itree.
  - unpriv_halt. specialize (H b). do 2 step. eapply iter_bind_shalt_aux1; eauto with itree.
  - unpriv_halt. specialize (H a). do 2 step. eapply iter_bind_shalt_aux2; eauto with itree.
Qed. 

Lemma secure_eqit_iter : forall b1 b2 E A1 A2 B1 B2 (RA : A1 -> A2 -> Prop) (RB : B1 -> B2 -> Prop)
                           Label priv l
                           (body1 : A1 -> itree E (A1 + B1) ) (body2 : A2 -> itree E (A2 + B2) )
                           (a1 : A1) (a2 : A2),
    RA a1 a2 ->
    (forall a1 a2, RA a1 a2 -> eqit_secure b1 b2 Label priv (HeterogeneousRelations.sum_rel RA RB) l (body1 a1) (body2 a2) ) ->
    eqit_secure b1 b2 Label priv RB l (ITree.iter body1 a1) (ITree.iter body2 a2).
Proof.
  intros. rename H0 into Hbody. generalize dependent a2. revert a1.
  (* look into the more general secure_eqitC closure, see if that is weakly compatible, *)
  icoinduction c CIH.
  intros a1 a2 Ha. specialize (Hbody a1 a2 Ha) as Hbodya.
  step in Hbodya.
  unfold observe.
   (* write lemmas for unfolding the observe of iter *) cbn.
  hinduction Hbodya before E; intros; cbn; auto with itree.
  - inv H; cbn; eauto with itree. 
  - cbn. constructor. 
    eapply iter_bind_aux; eauto. 
  - constructor; auto. intro. eapply iter_bind_aux; eauto.
      apply H. 
  - unpriv_co.  
    eapply iter_bind_aux; eauto. apply H. 
  - unpriv_co. eapply iter_bind_aux; eauto. apply H. 
  - unpriv_co. eapply iter_bind_aux; eauto. apply H. 
  - unpriv_ind. (* here is  where it gets bad, I am pretty sure H0 does match up but could
                  take very particular *) unfold observe at 1. cbn.
    eauto.
  - unpriv_ind. unfold observe at 3. cbn. eauto.
  -  unpriv_halt. do 2 step. 
      eapply iter_bind_shalt_aux1; eauto. 
  - unpriv_halt. do 2 step.  eapply iter_bind_shalt_aux2; eauto.
  - unpriv_halt.  specialize (H b). do 2 step. 
    eapply iter_bind_shalt_aux1; eauto. 
  - unpriv_halt.  specialize (H a). do 2 step. eapply iter_bind_shalt_aux2; eauto.
Qed.

Lemma secure_eqit_ret : forall b1 b2 (E : Type -> Type) Label priv l (R1 R2 : Type) (RR : R1 -> R2 -> Prop) (r1 : R1) (r2 : R2),
    RR r1 r2 -> @eqit_secure b1 b2 E R1 R2 Label priv RR l (Ret r1) (Ret r2).
Proof.
  intros. step. constructor. auto.
Qed.
