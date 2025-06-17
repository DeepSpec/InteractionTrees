(** * Theorems for [ITree.Interp.Handler] *)

(* begin hide *)
From Coq Require Import
     Setoid
     Morphisms
     RelationClasses.

From Paco Require Import paco.

From ITree Require Import
     Basics.Basics
     Basics.Category
     Basics.CategoryFacts
     Core.ITreeDefinition
     Eq.Eqit
     Eq.UpToTaus
     Eq.Paco2
     Indexed.Sum
     Indexed.Function
     Indexed.Relation
     Interp.Interp
     Interp.Handler
     Interp.Recursion
     Interp.TranslateFacts
     Interp.InterpFacts
     Interp.RecursionFacts.

Import ITreeNotations.
Import ITree.Basics.Basics.Monads.

Local Open Scope itree_scope.

(* end hide *)

Section HandlerCategory.

Local Opaque eutt ITree.bind interp ITree.trigger.

Instance Proper_Cat_Handler {A B C}
  : @Proper (Handler A B -> Handler B C -> Handler A C)
            (eq2 ==> eq2 ==> eq2)
            cat.
Proof.
  cbv; intros.
  apply eutt_interp; auto.
Qed.

Instance CatIdR_Handler : CatIdR Handler.
Proof.
  cbv; intros.
  rewrite interp_trigger_h. reflexivity.
Qed.

Instance CatIdL_Handler : CatIdL Handler.
Proof.
  cbv; intros.
  rewrite interp_trigger.
  reflexivity.
Qed.

Instance CatAssoc_Handler : CatAssoc Handler.
Proof.
  cbv; intros.
  rewrite interp_interp.
  reflexivity.
Qed.

Global Instance Category_Handler : Category Handler.
Proof.
  split; typeclasses eauto.
Qed.

Global Instance InitialObject_Handler : InitialObject Handler void1.
Proof.
  cbv; contradiction.
Qed.

Instance Proper_Case_Handler {A B C}
  : @Proper (Handler A C -> Handler B C -> Handler (A +' B) C)
            (eq2 ==> eq2 ==> eq2)
            case_.
Proof.
  cbv; intros.
  destruct (_ : sum1 _ _ _); auto.
Qed.

Instance CaseInl_Handler : CaseInl Handler sum1.
Proof.
  cbv; intros.
  rewrite interp_trigger.
  reflexivity.
Qed.

Instance CaseInr_Handler : CaseInr Handler sum1.
Proof.
  cbv; intros.
  rewrite interp_trigger.
  reflexivity.
Qed.

Instance CaseUniversal_Handler : CaseUniversal Handler sum1.
Proof.
  cbv; intros.
  destruct (_ : sum1 _ _ _).
  - rewrite <- H, interp_trigger. reflexivity.
  - rewrite <- H0, interp_trigger. reflexivity.
Qed.

Global Instance Coproduct_Handler : Coproduct Handler sum1.
Proof.
  split; typeclasses eauto.
Qed.

Local Opaque Recursion.interp_mrec.

Instance Proper_Iter_Handler {A B}
  : @Proper (Handler A (A +' B) -> Handler A B)
            (eq2 ==> eq2)
            iter.
Proof.
  repeat intro.
  apply Proper_interp_mrec; auto.
Qed.

Instance IterUnfold_Handler : IterUnfold Handler sum1.
Proof.
  cbv; intros.
  rewrite interp_mrec_as_interp.
  reflexivity.
Qed.

Instance IterNatural_Handler : IterNatural Handler sum1.
Proof.
  cbv; intros.
  pattern f.
  match goal with
  | [ |- ?G ?f ] =>
    enough (HHH : G (fun T e => Tau (f T e))); cbn in *
  end.
  { etransitivity; [etransitivity; [|eapply HHH] |]; clear.
    - symmetry. apply euttge_sub_eutt, euttge_interp.
      + reflexivity.
      + apply euttge_interp_mrec; repeat intro; apply tau_euttge.
    - apply euttge_sub_eutt, euttge_interp_mrec.
      + intros ? ?. apply euttge_interp.
        * reflexivity.
        * apply tau_euttge.
      + rewrite tau_euttge. reflexivity.
  }
  match goal with
  | [ |- _ _ (_ _ _ (_ ?h0 _ _)) ] =>
    remember h0 as h eqn:EQh
    (* h is pretty big and duplicating it slows down the display of the goal,
       so we try to rewrite with EQh only when necessary. *)
  end.
  remember (Tau (f T a0)) as t eqn:tmp_t. clear tmp_t.
  revert t; einit; ecofix CIH; intros t.
  rewrite (itree_eta t).
  destruct (observe t).
  - rewrite unfold_interp_mrec; cbn.
    rewrite 2 interp_ret.
    rewrite unfold_interp_mrec.
    reflexivity.
  - rewrite unfold_interp_mrec; cbn.
    rewrite 2 interp_tau.
    rewrite (unfold_interp_mrec _ _ (Tau _)); cbn.
    estep.
  - rewrite unfold_interp_mrec; cbn.
    rewrite interp_vis.
    destruct e; cbn.
    + rewrite interp_tau.
      rewrite 2 interp_mrec_bind, interp_bind.
      subst h; cbn.
      rewrite interp_trigger.
      rewrite unfold_interp_mrec; cbn.
      rewrite interp_mrec_trigger; cbn.
      unfold Recursion.mrec.
      rewrite !interp_tau.
      rewrite (unfold_interp_mrec _ _ (Tau _)); cbn.
      rewrite !bind_tau.
      etau. rewrite tau_euttge, <- interp_bind, <- 2 interp_mrec_bind.
      setoid_rewrite (tau_euttge (interp _ _)).
      rewrite <- interp_bind.
      auto with paco.
    + rewrite interp_vis.
      rewrite interp_mrec_bind.
      subst h; cbn.
      Local Transparent eutt.
      ebind. apply (pbc_intro_h _ _ _ _ _ eq).
      { rewrite interp_mrec_as_interp, interp_interp.
        rewrite <- interp_id_h at 1.
        eapply eutt_interp; try reflexivity.
        intros ? ?.
        rewrite interp_trigger; cbn.
        reflexivity. }
      intros ? _ [].
      rewrite (unfold_interp_mrec _ _ (Tau _)); cbn.
      etau.
      rewrite tau_euttge.
      auto with paco.
Qed.

Section DinatSimulation.

Context {A B C : Type -> Type}.
Context (f0 : A ~> itree (B +' C)) (g0 : B ~> itree (A +' C)).
Context {R : Type}.

Context (f := fun T e => Tau (f0 T e)) (g := fun T e => Tau (g0 T e)).

Inductive interleaved
  : itree (A +' C) R -> itree (B +' C) R -> Prop :=
| interleaved_Ret r : interleaved (Ret r) (Ret r)
| interleaved_Left {U} (t : itree _ U) k1 k2 :
    (forall (x : U), interleaved (k1 x) (k2 x)) ->
    interleaved (interp (handle (case_ g inr_)) t >>= k1) (t >>= k2)
| interleaved_Right {U} (t : itree _ U) k1 k2 :
    (forall (x : U), interleaved (k1 x) (k2 x)) ->
    interleaved (t >>= k1) (interp (handle (case_ f inr_)) t >>= k2)
.
#[local] Hint Constructors interleaved : itree.

Let hg := @case_ _ Handler _ _ _ _ _ g inr_.
Let hf := @case_ _ Handler _ _ _ _ _ f inr_.

Theorem interleaved_mrec : forall t1 t2,
    interleaved t1 t2 ->
    Recursion.interp_mrec (cat f (case_ g inr_)) t1
  ≈ Recursion.interp_mrec (cat g (case_ f inr_)) t2.
Proof.
  einit; ecofix CIH; intros.
  induction H0.
  - rewrite 2 unfold_interp_mrec; cbn. estep.
  - rewrite (itree_eta t); destruct (observe t).
    + rewrite interp_ret, 2 bind_ret_l. auto.
    + rewrite interp_tau, 2 bind_tau, 2 unfold_interp_mrec; cbn.
      estep.
    + rewrite interp_vis, bind_vis.
      rewrite bind_bind.
      rewrite (unfold_interp_mrec _ _ (Vis _ _)); cbn.
      destruct e; cbn. setoid_rewrite (tau_euttge (interp _ _)).
      * unfold cat at 3, Cat_Handler at 3, Handler.cat.
        change (g X b) with (Tau (g0 X b)).
        rewrite bind_tau, unfold_interp_mrec; cbn.
        etau. rewrite tau_euttge. ebase.
      * unfold inr_, Inr_sum1_Handler, Handler.inr_, Handler.htrigger.
        rewrite bind_trigger.
        rewrite unfold_interp_mrec; cbn.
        evis; intros; etau. rewrite tau_euttge. ebase.
  - rewrite (itree_eta t); destruct (observe t).
    + rewrite interp_ret, 2 bind_ret_l. auto.
    + rewrite interp_tau, 2 bind_tau, 2 unfold_interp_mrec; cbn.
      estep.
    + rewrite interp_vis, bind_vis.
      rewrite bind_bind.
      rewrite (unfold_interp_mrec _ _ (Vis _ _)); cbn.
      destruct e; cbn. setoid_rewrite (tau_euttge (interp _ _)).
      * unfold cat at 2, Cat_Handler at 2, Handler.cat.
        change (f X a) with (Tau (f0 X a)).
        rewrite !bind_tau, (unfold_interp_mrec _ _ (Tau _)); cbn.
        etau. rewrite tau_euttge. ebase.
      * unfold inr_, Inr_sum1_Handler, Handler.inr_, Handler.htrigger.
        rewrite bind_trigger.
        rewrite unfold_interp_mrec; cbn.
        evis; intros; etau. rewrite tau_euttge. ebase.
Qed.

End DinatSimulation.

Local Opaque eutt.

Instance IterDinatural_Handler : IterDinatural Handler sum1.
Proof.
  cbv; intros a b c f0 g0 T a0.
  pose (f := fun T e => Tau (f0 T e)). pose (g := fun T e => Tau (g0 T e)).
  enough (
      Recursion.interp_mrec (cat f (case_ g inr_))
                            (interp (case_ g inr_) (f _ a0))
    ≈ interp (mrecursive (cat g (case_ f inr_))) (f _ a0)).
  { cbv in H. etransitivity; [etransitivity; [|apply H]|]; clear H.
    - symmetry. apply euttge_sub_eutt, euttge_interp_mrec.
      1: intros ? ?.
      1,2: rewrite tau_euttge; apply euttge_interp; try reflexivity.
      1,2: intros ? []; [apply tau_euttge| reflexivity].
    - apply euttge_sub_eutt, euttge_interp; [ | apply tau_euttge].
      intros ? []; try reflexivity.
      rewrite tau_euttge. apply euttge_interp_mrec.
      intros ? ?.
      rewrite tau_euttge.
      all: apply euttge_interp; try reflexivity.
      all: intros ? []; [apply tau_euttge | reflexivity].
  }
  rewrite <- interp_mrec_as_interp.

  rewrite <- (bind_ret_r (interp _ _)).
  rewrite <- (bind_ret_r (f _ a0)) at 2.

  apply interleaved_mrec.
  do 2 constructor.
Qed.

Import Recursion.

Instance IterCodiagonal_Handler : IterCodiagonal Handler sum1.
Proof.
  cbv; intros a b f0 T x.
  remember (f0 T x) as t eqn:EQt; clear.
  pose (f := fun T e => Tau (f0 T e)).
  enough (interp_mrec (fun _ d => interp_mrec f (f _ d))
                      (interp_mrec f t)
          ≈ interp_mrec (fun _ e => interp (fun _ ab =>
                                              match ab with
                                              | inl1 x => ITree.trigger (inl1 x)
                                              | inr1 y => ITree.trigger y
                                              end) (f _ e))
                        (interp (fun _ ab =>
                                   match ab with
                                   | inl1 x => ITree.trigger (inl1 x)
                                   | inr1 y => ITree.trigger y
                                   end) t)).
  { subst f. etransitivity; [etransitivity; [| apply H] |]; clear H.
    - symmetry. apply euttge_sub_eutt, euttge_interp_mrec.
      + intros ? ?. apply euttge_interp_mrec; try apply tau_euttge.
        intros ? ?. apply tau_euttge.
      + apply euttge_interp_mrec; repeat intro; reflexivity + rewrite tau_euttge.
        reflexivity.
    - apply euttge_sub_eutt, euttge_interp_mrec; repeat intro;
        apply euttge_interp; try reflexivity.
      apply tau_euttge.
  }
  revert t. einit; ecofix CIH. intros.
  rewrite (itree_eta t); destruct (observe t); cbn.
  all: rewrite (unfold_interp_mrec _ _ (go _)), unfold_interp; cbn.
  1,2: rewrite unfold_interp_mrec; cbn.
  1,2: rewrite (unfold_interp_mrec _ _ (go _)); estep.
  destruct e.
  - rewrite (interp_mrec_bind _ (ITree.trigger _)).
    rewrite interp_mrec_trigger; cbn.
    unfold Recursion.mrec.
    remember (f X a0) as fxa eqn:Hfxa; unfold f in Hfxa; subst fxa.
    rewrite interp_tau, unfold_interp_mrec; cbn.
    rewrite (unfold_interp_mrec _ _ (Tau _)); cbn.
    rewrite !bind_tau.
    etau.
    rewrite tau_euttge. setoid_rewrite tau_euttge.
    rewrite <- interp_mrec_bind, <- interp_bind.
    auto with paco.
  - rewrite bind_trigger.
    setoid_rewrite tau_euttge.
    rewrite 2 unfold_interp_mrec; cbn.
    destruct s; estep.
    rewrite <- interp_mrec_bind, <- interp_bind.
    auto with paco.
Qed.

Global Instance Iterative_Handler : Iterative Handler sum1.
Proof.
  split; typeclasses eauto.
Qed.

End HandlerCategory.

(** ** Uniformity *)

Import CatNotations.
#[local] Open Scope cat_scope.

#[local] Lemma observe_translate {E F} (h : E ~> F) {R} (t : itree E R) :
  observe (translate h t) =
  match observe t with
  | RetF r => RetF r
  | TauF t => TauF (translate h t)
  | VisF e k => VisF (h _ e) (fun x => translate h (k x))
  end.
Proof.
  change (observe (translate h t)) with (observe (translateF h (fun t => translate h t) (observe t))).
  destruct (observe t); reflexivity.
Qed.

Section Uniform.
Context {A B C : Type -> Type} (m : A ~> B).
Context (f : A ~> itree (A +' C)) (g : B ~> itree (B +' C)).

#[local] Definition mapl : (A +' C) ~> (B +' C) :=
  fun _ e => match e with inl1 a => inl1 (m _ a) | inr1 c => inr1 c end.

Context (Hfg : forall T (a : A T), g _ (m _ a) ≈ translate mapl (f _ a)).

#[local] Lemma interp_mrec_uniform_ R (u : itree (B +' C) R) (t : itree (A +' C) R) :
  u ≈ translate mapl t -> interp_mrec g u ≈ interp_mrec f t.
Proof.
  revert u t. ginit. pcofix CIH. intros u t H.
  punfold H. red in H.
  remember (observe (translate mapl t)) as ot eqn:Et.
  rewrite (unfold_interp_mrec g _ u).
  revert t Et. induction H; intros t Et; pclearbot;
    rewrite observe_translate in Et.
  - rewrite (unfold_interp_mrec f _ t).
    destruct (observe t); cbn in Et; inversion Et; subst. gstep; constructor; auto.
  - rewrite (unfold_interp_mrec f _ t).
    destruct (observe t); cbn in Et; inversion Et; subst; cbn.
    gstep; constructor. gbase. apply CIH. apply REL.
  - rewrite (unfold_interp_mrec f _ t).
    destruct (observe t) as [ | | X e' k' ]; try discriminate.
    (* Substitute [Et] without axiom K *)
    revert k1 REL.
    change (match @VisF (B +' C) R (itree (B +' C) R) _ e k2 with
            | VisF e k2 => forall k1 : _ -> itree (B +' C) R, (forall v, k1 v ≈ k2 v) ->
              gpaco2 (eqit_ eq true true id) (eqitC eq true true) bot2 r
                (_interp_mrec g (VisF e k1)) (_interp_mrec f (VisF e' k'))
            | _ => True
            end).
    rewrite Et. intros k1 REL.
    destruct e'; cbn.
    + gstep; constructor. gbase. apply CIH.
      rewrite translate_bind. apply eutt_clo_bind with (UU := eq); [apply Hfg|].
      intros ? _ []. apply REL.
    + gstep; constructor. intros x. red. gstep; constructor. gbase. apply CIH, REL.
  - cbn. rewrite tau_euttge, (unfold_interp_mrec g _ t1). apply IHeqitF. rewrite observe_translate; exact Et.
  - rewrite (unfold_interp_mrec f _ t).
    destruct (observe t) eqn:E; cbn in Et; inversion Et; subst; cbn.
    rewrite tau_euttge. apply IHeqitF. reflexivity.
Qed.
End Uniform.

(** Uniformity of [iter] along pure morphisms [Handler.htrigger m]: if [m] maps
    the recursive calls of [f] to those of [g], compatibly with their bodies,
    then it maps the fixpoint of [f] to the fixpoint of [g]. *)
Theorem iter_uniform_Handler {A B C : Type -> Type} (m : A ~> B)
    (f : Handler A (A +' C)) (g : Handler B (B +' C)) :
  f >>> bimap (Handler.htrigger m : Handler A B) (id_ C)
    ⩯ (Handler.htrigger m : Handler A B) >>> g ->
  iter f ⩯ (Handler.htrigger m : Handler A B) >>> iter g.
Proof.
  intros H T a.
  assert (Hfg : forall T (a : A T), g _ (m _ a) ≈ translate (mapl m) (f _ a)).
  { intros U b. specialize (H U b). cbv [cat Cat_Handler Handler.cat] in H.
    unfold Handler.htrigger at 2 in H. rewrite interp_trigger in H.
    rewrite <- H, translate_to_interp. apply eutt_interp; [|reflexivity].
    intros V [x|x]; cbv [bimap Bimap_Coproduct case_ Case_sum1_Handler Handler.case_
      cat Cat_Handler Handler.cat Handler.htrigger id_ Id_Handler Handler.id_
      inl_ inr_ Inl_sum1_Handler Inr_sum1_Handler Handler.inl_ Handler.inr_];
      rewrite interp_trigger; reflexivity. }
  cbv [cat Cat_Handler Handler.cat]. unfold Handler.htrigger. rewrite interp_trigger.
  symmetry. apply (interp_mrec_uniform_ m f g Hfg). apply Hfg.
Qed.

(** ** Unfolding recursive calls *)

(** These are purely equational consequences of [iter_codiagonal] and uniformity. *)
Section Unfold.
Context {D E : Type -> Type}.

Notation merge := (case_ inl_ (id_ _) : Handler (D +' (D +' E)) (D +' E)).
Notation keep := (bimap inl_ (id_ _) : Handler (D +' E) ((D +' D) +' E)).
Notation lft := (Handler.htrigger inl1 : Handler D (D +' D)).
Notation nabla := (Handler.htrigger (fun T (x : (D +' D) T) => match x with inl1 d | inr1 d => d end)
   : Handler (D +' D) D).

#[local] Lemma lft_inl : lft ⩯ inl_. Proof. reflexivity. Qed.
#[local] Lemma nabla_case : nabla ⩯ case_ (id_ _) (id_ _).
Proof. intros T [d|d]; reflexivity. Qed.

#[local] Lemma keep_fold : keep >>> bimap nabla (id_ _) ⩯ id_ _.
Proof.
  rewrite nabla_case, bimap_cat, case_inl, cat_id_l. apply bimap_id.
Qed.

(** Unfolding any subset of the recursive calls once does not change the fixpoint.
    Calls in [f] are labelled: [inl1] = "unfold once", [inr1 (inl1 _)] = "keep". *)
Theorem iter_unfold_some (f : Handler D (D +' (D +' E))) :
  iter (f >>> case_ (f >>> merge) (id_ _)) ⩯ iter (f >>> merge).
Proof.
  (* two copies of D: left = main, right = unfolded *)
  pose (w := case_ (f >>> bimap inr_ keep) (f >>> merge >>> keep >>> inr_)
     : Handler (D +' D) ((D +' D) +' ((D +' D) +' E))).
  pose (u := f >>> case_ (f >>> merge) (id_ _)).
  assert (Hr : inr_ >>> iter w ⩯ f >>> merge >>> keep).
  { rewrite iter_unfold. unfold w at 1.
    rewrite <- cat_assoc, case_inr, !cat_assoc, case_inr, cat_id_r. reflexivity. }
  assert (Hw : iter w ⩯ case_ u (f >>> merge) >>> keep).
  { apply (coprod_split _ _).
    - rewrite iter_unfold. unfold w at 1.
      rewrite <- cat_assoc, case_inl, cat_assoc, bimap_case, cat_id_r, Hr.
      rewrite <- cat_assoc, case_inl. unfold u.
      rewrite !cat_assoc, !cat_case, !cat_id_l, !cat_assoc, !cat_case, !cat_id_l.
      reflexivity.
    - rewrite Hr, <- cat_assoc, case_inr. reflexivity. }
  assert (H1 : iter u ⩯ lft >>> iter (iter w)).
  { apply iter_uniform_Handler. rewrite Hw, lft_inl, <- cat_assoc, case_inl. reflexivity. }
  assert (H2 : iter (w >>> case_ inl_ (id_ _)) ⩯ nabla >>> iter (f >>> merge)).
  { apply iter_uniform_Handler. rewrite nabla_case at 2. apply (coprod_split _ _).
    - rewrite <- (cat_assoc inl_ (case_ (id_ _) (id_ _))), case_inl, cat_id_l.
      unfold w. rewrite <- !cat_assoc, case_inl, !cat_assoc.
      apply category_proper_cat; [reflexivity|].
      rewrite <- cat_assoc, bimap_case, cat_id_r, cat_case, keep_fold.
      rewrite cat_assoc, inl_bimap, <- cat_assoc, nabla_case, case_inr, cat_id_l.
      reflexivity.
    - rewrite <- (cat_assoc inr_ (case_ (id_ _) (id_ _))), case_inr, cat_id_l.
      unfold w. rewrite <- !cat_assoc, case_inr, !cat_assoc.
      rewrite <- (cat_assoc inr_ (case_ _ _)), case_inr, cat_id_l, keep_fold, cat_id_r.
      reflexivity. }
  change (iter u ⩯ iter (f >>> merge)). rewrite H1, iter_codiagonal, H2, <- cat_assoc, lft_inl, nabla_case, case_inl.
  apply cat_id_l.
Qed.

(** Special case where every call is unfolded once. *)
Corollary iter_square (f : Handler D (D +' E)) :
  iter (f >>> case_ f inr_) ⩯ iter f.
Proof.
  pose proof (iter_unfold_some (f >>> bimap (id_ _) inr_)) as H.
  assert (K : f >>> bimap (id_ _) inr_ >>> merge ⩯ f).
  { rewrite cat_assoc, bimap_case, cat_id_l, cat_id_r, <- case_eta, cat_id_r. reflexivity. }
  rewrite K in H. rewrite cat_assoc, bimap_case, cat_id_l, cat_id_r in H. exact H.
Qed.
End Unfold.

(** Inlining every recursive call once does not change the fixpoint. *)
Theorem mrec_loop2 {D E} (ctx : D ~> itree (D +' E)) {R} {d : D R}
  : mrec ctx d ≈ mrec (Handler.cat ctx (Handler.case_ ctx inr_)) d.
Proof. symmetry. apply (iter_square ctx). Qed.

Corollary interp_mrec_loop2 {D E} (ctx : D ~> itree (D +' E)) {R} {t : itree (D +' E) R}
  : interp_mrec ctx t ≈ interp_mrec (Handler.cat ctx (Handler.case_ ctx inr_)) t.
Proof.
  rewrite 2 interp_mrec_as_interp.
  apply eutt_interp; [| reflexivity].
  intros T [d|e]; [apply mrec_loop2 | reflexivity].
Qed.
