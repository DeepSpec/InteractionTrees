(** * Pointwise lifting of monotone functions *)

(** A family of monotone functions [b i : mon (X i)] can be run in parallel
  as a single monotone function [pointwise b : mon (forall i, X i)].
  Its greatest fixed point, and more generally the elements of its chain, are
  computed componentwise.

  This is why relations such as [eqit] and [rutt] can be defined with their
  parameters [R1 R2 RR] outside of the [gfp]. When a proof must relate several
  instances at once (for example, in the bind lemmas, the relation on results
  of the first computation and the relation on final results), use a chain
  of [pointwise b]: its components are all at the same stage of the iteration. *)

From Stdlib Require Import Setoid Morphisms.
From Coinduction Require Import all.

Section Pointwise.
Context {I : Type} {X : I -> Type} {L : forall i, CompleteLattice (X i)}.
Variable b : forall i, mon (X i).

Definition pw_body (x : forall i, X i) : forall i, X i := fun i => b i (x i).
Lemma pw_mono : Proper (leq ==> leq) pw_body.
Proof. intros x y H i. apply (Hbody (b i)). exact (H i). Qed.
Definition pointwise : mon (forall i, X i) := {| body := pw_body; Hbody := pw_mono |}.

(* Infima are computed componentwise. *)
Lemma inf_at (T : (forall i, X i) -> Prop) i :
  inf T i == inf (fun y => exists x, T x /\ y == x i).
Proof.
  apply antisym.
  - apply inf_spec. intros y [x [Hx Hy]]. rewrite Hy. exact (leq_infx T x Hx i).
  - assert (K : (fun j => inf (fun y => exists x, T x /\ y == x j)) <= inf T).
    { apply inf_spec. intros x Hx j. apply leq_infx. exists x. split; [exact Hx | reflexivity]. }
    exact (K i).
Qed.

(** Every component of a chain element of [pointwise b] is a chain element of [b i]... *)
Lemma pointwise_proj (c : Chain pointwise) i : exists c' : Chain (b i), elem c' == elem c i.
Proof.
  apply (tower (P := fun x : forall i, X i => exists c' : Chain (b i), elem c' == x i)).
  - intros T HT.
    pose (U := fun y => C (b i) y /\ exists x, T x /\ y == x i).
    assert (HU : C (b i) (inf U)) by (apply Cinf; intros y [Hy _]; exact Hy).
    exists (chain HU). cbn [elem]. rewrite inf_at. apply antisym.
    + apply inf_spec. intros y [x [Hx Hy]]. destruct (HT x Hx) as [c' Hc'].
      rewrite Hy, <- Hc'. apply leq_infx. split; [apply Celem | eauto].
    + apply inf_spec. intros y [_ Hy]. apply leq_infx. exact Hy.
  - clear c. intros c [c' H]. exists (chain_b c'). cbn. unfold pw_body. now rewrite H.
Qed.

(** ... and every chain element of [b i] arises in this way. *)
Lemma pointwise_lift i (c : Chain (b i)) : exists c' : Chain pointwise, elem c == elem c' i.
Proof.
  apply (tower (P := fun y => exists c' : Chain pointwise, y == elem c' i)).
  - intros T HT.
    pose (U := fun x => C pointwise x /\ exists y, T y /\ y == x i).
    assert (HU : C pointwise (inf U)) by (apply Cinf; intros x [Hx _]; exact Hx).
    exists (chain HU). cbn [elem]. rewrite inf_at. apply antisym.
    + apply inf_spec. intros y [x [[_ [z [Hz Hx]]] Hy]]. rewrite Hy, <- Hx. now apply leq_infx.
    + apply inf_spec. intros y Hy. destruct (HT y Hy) as [c' Hc'].
      rewrite Hc'. apply leq_infx. exists (elem c'). split; [split; [apply Celem | eauto] | reflexivity].
  - clear c. intros c [c' H]. exists (chain_b c'). cbn. unfold pw_body. now rewrite H.
Qed.

Lemma pointwise_gfp i : gfp pointwise i == gfp (b i).
Proof.
  apply antisym.
  - apply leq_gfp. exact (gfp_pfp pointwise i).
  - assert (K : (fun j => gfp (b j)) <= gfp pointwise).
    { apply leq_gfp. intro j. exact (gfp_pfp (b j)). }
    exact (K i).
Qed.
End Pointwise.

(** Index type for families of relations parameterized by a heterogeneous
  relation on results. *)
Record hrel_idx : Type := HRel
  { hrel_dom : Type; hrel_cod : Type; hrel_rel : hrel_dom -> hrel_cod -> Prop }.
Arguments HRel {_ _} _.
