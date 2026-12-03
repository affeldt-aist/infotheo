(* infotheo: information theory and error-correcting codes in Rocq            *)
(* Copyright (C) 2026 infotheo authors, license: LGPL-2.1-or-later            *)
From mathcomp Require Import boot order ssralg ssrnum interval.
From mathcomp Require Import ring_tactic arithmetic_tactic.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable. (* imported for inv_fun *)
From mathcomp Require Import boolp classical_sets.
(* ssrfun and functions are defining incompatible notations [fun ... ]*)
#[warning="-notation-incompatible-prefix"]
From mathcomp Require Import functions.
From mathcomp Require Import set_interval.
From mathcomp Require Import reals topology normedtype.
From mathcomp Require Import realfun derive exp.
Require Import realType_ext ssralg_ext.

(**md**************************************************************************)
(* # Additional lemmas about differentiation and derivatives                  *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.

Section is_derive.

Lemma is_deriveD_eq d [R : numFieldType] [V W : normedModType d R] [f g : V -> W]
  [x v : V] [Df Dg D : W] :
  is_derive x v f Df -> is_derive x v g Dg -> Df + Dg = D ->
  is_derive x v (f + g) D.
Proof. by move=> ? ? <-; exact: is_deriveD. Qed.

Lemma is_deriveB_eq d [R : numFieldType] [V W : normedModType d R] [f g : V -> W]
  [x v : V] [Df Dg D : W] :
  is_derive x v f Df -> is_derive x v g Dg -> Df - Dg = D ->
  is_derive x v (f - g) D.
Proof. by move=> ? ? <-; exact: is_deriveB. Qed.

Lemma is_deriveN_eq d [R : numFieldType] [V W : normedModType d R] [f : V -> W]
  [x v : V] [Df D : W] :
  is_derive x v f Df -> - Df = D -> is_derive x v (- f) D.
Proof. by move=> ? <-; exact: is_deriveN. Qed.

Lemma is_deriveM_eq d [R : numFieldType] [V : normedModType d R] [f g : V -> R]
  [x v : V] [Df Dg D : R] :
  is_derive x v f Df -> is_derive x v g Dg ->
  f x *: Dg + g x *: Df = D ->
  is_derive x v (f * g) D.
Proof. by move=> ? ? <-; exact: is_deriveM. Qed.

Lemma is_deriveV_eq [R : realType] [f : R -> R] [x v Df D : R] :
  f x != 0 ->
  is_derive x v f Df ->
  - f x ^- 2 *: Df = D ->
  is_derive x v (inv_fun f) D.
Proof. by move=> ? ? <-; exact: is_deriveV. Qed.

Lemma is_deriveZ_eq d [R : numFieldType] [V W : normedModType d R] [f : V -> W]
  (k : R) [x v : V] [Df D : W] :
  is_derive x v f Df -> k *: Df = D ->
  is_derive x v (k \*: f) D.
Proof. by move=> ? <-; exact: is_deriveZ. Qed.

Lemma is_deriveX_eq d [R : numFieldType] [V : normedModType d R] [f : V -> R]
  (n : nat) [x v : V] [Df D: R] :
  is_derive x v f Df -> (n.+1%:R * f x ^+ n) *: Df = D ->
  is_derive x v (f ^+ n.+1) D.
Proof. by move=> ? <-; exact: is_deriveX. Qed.

Lemma is_derive_sum_eq d [R : numFieldType] [V W : normedModType d R] [n : nat]
  [h : 'I_n -> V -> W] [x v : V] [Dh : 'I_n -> W] [D : W] :
  (forall i : 'I_n, is_derive x v (h i) (Dh i)) ->
  \sum_(i < n) Dh i = D ->
  is_derive x v (\sum_(i < n) h i) D.
Proof. by move=> ? <-; exact: is_derive_sum. Qed.

Lemma is_derive1_lnf [R : realType] [f : R -> R] [x Df : R] :
  is_derive x 1 f Df -> 0 < f x ->
  is_derive x 1 (ln (R := R) \o f) (Df / f x).
Proof.
move=> hf fx0.
rewrite mulrC; apply: is_derive1_comp.
exact: is_derive1_ln.
Qed.

Lemma is_derive1_lnf_eq [R : realType] [f : R -> R] [x Df D : R] :
  is_derive x 1 f Df -> 0 < f x ->
  Df / f x = D ->
  is_derive x 1 (ln (R := R) \o f) D.
Proof. by move=> ? ? <-; exact: is_derive1_lnf. Qed.

End is_derive.

Section near_eq.

(* TODO: check open_subball in MathComp-Analysis 1.9.0 *)
Lemma open_norm_subball d (R : numFieldType) (M : normedModType d R)
  (A : set M) (x : M) :
  open A -> A x ->
  \forall e \near (0 : R)^'%classic, (ball x `|e| `<=` A)%classic.
Proof.
move/(@conj (open A) _)/[apply] => -[oA] /(open_mem_nbhs oA) /nbhsr0P.
rewrite -!nbhs_nearE => H.
under [X in nbhs _ X]funext=> e.
  rewrite /subset.
  under eq_forall=> y do rewrite -ball_normE /=.
  over.
case: H=> e /= e0 He.
exists e=> //= e' /=.
rewrite distrC subr0=> e'e e'0 y xye'.
apply: (He `|e'|).
- by rewrite /= distrC subr0 normr_id.
- by rewrite normr_gt0.
- exact: ltW.
Qed.

Let DQ d (R : numFieldType) (V W : normedModType d R) (f : V -> W) v a h :=
  (h^-1 *: (f (h *: v + a) - f a)).

Let near_eq_difference_quotient d (R : numFieldType) (V W : normedModType d R)
  (f g : V -> W) (a v : V) :
  v != 0 -> (\forall a0 \near a, f a0 = g a0) ->
  \forall h \near nbhs (0^')%classic, DQ f v a h = DQ g v a h.
Proof.
move=> vn0 fg.
have fg0: \forall h \near (0^')%classic, f (h *: v + a) = g (h *: v + a).
  have:= fg.
  rewrite -!nbhs_nearE nbhsE => -[] U [] oU Ua Ufg.
  have:= open_norm_subball oU Ua; case=> e /= e0 eU.
  exists (e * `|2 *: v|^-1)=> /=.
    rewrite mulr_gt0// invr_gt0 normrZ mulr_gt0// ?(normr_gt0 v)//.
    by rewrite normr_nat ltr0Sn.
  move=> h /= /[1!distrC] /[!subr0] he2v h0.
  apply/(Ufg (h *: v + a))/(eU (h * `| 2 *: v|)).
  - rewrite /= distrC subr0 normrM normr_id -ltr_pdivlMr//.
    rewrite normrZ mulr_gt0// ?(normr_gt0 v)//.
    by rewrite normr_nat ltr0Sn.
  - rewrite mulf_neq0// normrZ.
    rewrite mulf_neq0// normr_eq0//.
    by rewrite pnatr_eq0.
  - rewrite -ball_normE /=.
    rewrite opprD addrCA subrr addr0 normrN !normrZ !normr_id.
    rewrite mulrCA ltr_pMl// ?mulr_gt0// ?normr_gt0//.
    by rewrite [ltLHS](_ : 1 = 1%:R)// normr_nat ltr_nat.
have:= fg0 => /filterS.
rewrite /DQ; apply=> h ->.
move: fg.
by rewrite -nbhs_nearE nbhsE=> -[] U [] oU Ua /(_ a Ua) ->.
Qed.

Lemma near_eq_derive d (R : numFieldType) (V W : normedModType d R)
  (f g : V -> W) (a v : V) :
  v != 0 -> (\forall a0 \near a, f a0 = g a0) -> 'D_v f a = 'D_v g a.
Proof.
move=> vn0 fg.
rewrite /derive.
suff-> : (DQ f v a h @[h --> 0^'])%classic = (DQ g v a h @[h --> 0^'])%classic
  by [].
have Dfg := near_eq_difference_quotient vn0 fg.
rewrite eqEsubset; split; apply: near_eq_cvg=> //.
by move/filterS: Dfg; apply=> ?; exact: fsym.
Qed.

Lemma near_eq_derivable d (R : numFieldType) (V W : normedModType d R)
  (f g : V -> W) (a v : V) :
  v != 0 -> (\forall a0 \near a, f a0 = g a0) -> derivable f a v = derivable g a v.
Proof.
move=> vn0 nfg.
rewrite /derivable.
suff-> : (DQ f v a h @[h --> 0^'])%classic = (DQ g v a h @[h --> 0^'])%classic
  by [].
have Dfg := near_eq_difference_quotient vn0 nfg.
rewrite eqEsubset; split; apply: near_eq_cvg=> //.
by move/filterS: Dfg; apply=> ?; exact: fsym.
Qed.

Lemma near_eq_is_derive d (R : numFieldType) (V W : normedModType d R)
  (f g : V -> W) (a v : V) (df : W) :
  v != 0 -> (\forall a0 \near a, f a0 = g a0) ->
  is_derive a v f df = is_derive a v g df.
Proof.
move=> vn0; move: f g.
suff fg f g (nfg : \forall x \near a, f x = g x) :
  is_derive a v f df -> is_derive a v g df.
  move=> f g nfg; apply: propext; split; apply: fg => //.
  by near do apply/esym.
move/[dup]/@ex_derive=> H.
move/@derive_val<-.
rewrite (near_eq_derive vn0 nfg).
apply/derivableP.
by rewrite -(near_eq_derivable vn0 nfg).
Unshelve. all: by end_near. Qed.

End near_eq.
Arguments near_eq_derive [d R V W] f g [a].
Arguments near_eq_derivable [d R V W] f g [a].
Arguments near_eq_is_derive [d R V W] f g [a].

Section derivable_monotone.

(* close to gtr0_derive1_lt in MathComp-Analysis (derive.v);
   but this can handle cases with +-oo boundaries *)
(* TODO: generalize gtr0_derive1_lt to subsume this (using the interior operator?) *)
Lemma derivable1_mono [R : realType] (a b : itv_bound R) (f : R -> R) (x y : R) :
  x \in Interval a b -> y \in Interval a b ->
  {in Interval a b, forall x, derivable f x 1} ->
  (forall t : R, forall Ht : t \in `]x, y[, 0 < 'D_1 f t) ->
  x < y -> f x < f y.
Proof.
rewrite !itv_boundlr=> /andP [ax xb] /andP [ay yb].
move=> derivable_f df_pos xy.
have HMVT1: ({within `[x, y], continuous f})%classic.
  apply: derivable_within_continuous=> z /[!itv_boundlr] /andP [xz zy].
  apply: derivable_f.
  by rewrite itv_boundlr (le_trans ax xz) (le_trans zy yb).
have HMVT0: forall z : R, z \in `]x, y[ -> is_derive z 1 f ('D_1 f z).
  move=> z /[!itv_boundlr] /andP [xz zy].
  apply/derivableP/derivable_f.
  rewrite itv_boundlr.
  rewrite (le_trans (le_trans ax (lexx x : BLeft x <= BRight x)%O) xz).
  by rewrite (le_trans (le_trans zy (lexx y : BLeft y <= BRight y)%O) yb).
rewrite -subr_gt0.
have[z xzy ->]:= MVT xy HMVT0 HMVT1.
by rewrite mulr_gt0// ?df_pos// subr_gt0.
Qed.

(* similar; corresponds to ger0_derive1_le *)
Lemma derivable1_homo [R : realType] (a b : itv_bound R) (f : R -> R) (x y : R) :
  x \in Interval a b -> y \in Interval a b ->
  {in Interval a b, forall x, derivable f x 1} ->
  (forall t:R, forall Ht : t \in `]x, y[, 0 <= 'D_1 f t) ->
  x <= y -> f x <= f y.
Proof.
rewrite !itv_boundlr=> /andP [ax xb] /andP [ay yb].
move=> derivable_f df_nneg xy.
have HMVT1: ({within `[x, y], continuous f})%classic.
  apply: derivable_within_continuous=> z /[!itv_boundlr] /andP [xz zy].
  apply: derivable_f.
  by rewrite itv_boundlr (le_trans ax xz) (le_trans zy yb).
have HMVT0: forall z : R, z \in `]x, y[ -> is_derive z 1 f ('D_1 f z).
  move=> z /[!itv_boundlr] /andP [xz zy].
  apply/derivableP/derivable_f.
  rewrite itv_boundlr.
  rewrite (le_trans (le_trans ax (lexx x : BLeft x <= BRight x)%O) xz).
  by rewrite (le_trans (le_trans zy (lexx y : BLeft y <= BRight y)%O) yb).
rewrite -subr_ge0.
move: xy; rewrite le_eqVlt=> /orP [/eqP-> | xy]; first by rewrite subrr.
have[z xzy ->]:= MVT xy HMVT0 HMVT1.
by rewrite mulr_ge0// ?df_nneg// subr_ge0 ltW.
Qed.

End derivable_monotone.

(* TODO: upstream *)
Section is_deriveEZ1.
Context {R : realFieldType} (V := R)
  {d : filter_display} {W : normedModType d R}.
Implicit Types (a v : V) (f : V -> W) (df : W).
Local Open Scope classical_set_scope.

Lemma derivable_diff f (x v : V) :
  v != 0 -> derivable f x v -> differentiable f x.
Proof.
move=> v0 /derivable1P /derivable1_diffP.
set F := (F in differentiable F 0).
move=> H.
rewrite (_ : f = F \o (fun h => (h - x) / v)).
  rewrite /F; apply: boolp.funext => a /=.
  by rewrite -mulr_regl -mulrA mulVf// mulr1 subrK.
apply: differentiable_comp => //.
by rewrite subrr mul0r.
Qed.

(* TODO: W for weakening or widening, not sure this is good naming *)
Lemma derivable1W f (x v : V) :
  derivable f x 1 -> derivable f x v.
Proof. by move/derivable1_diffP; exact: diff_derivable. Qed.
Arguments derivable1W {f x}.

Lemma derivable1WP f (x v : V) :
  v != 0 -> derivable f x v <-> derivable f x 1.
Proof.
move=> v0; split.
  by move/(derivable_diff v0)/derivable1_diffP.
exact: derivable1W.
Qed.

(* TODO: upstream? *)
#[local]
Lemma eqr_scaleVrZr : forall [F : fieldType] [V : lmodType F] [x y : V] [z : F],
    z != 0 -> z^-1 *: y = x <-> y = z *: x.
Proof.
move=> ????? z0.
rewrite !(rwP eqP).
rewrite -[in X in X <-> _](inj_eq (scalerI z0)).
by rewrite scalerA divff// scale1r.
Qed.

(* TODO: better name? *)
Lemma deriveEZ1 a v f :
  v != 0 ->
  derivable f a 1 ->
  derive f a v = v *: derive f a 1.
Proof.
move=> v0 /[dup] f_derivable1 /(derivable1W v) f_derivable.
have V0 : v^-1 != 0 by rewrite invr_eq0.
rewrite -eqr_scaleVrZr//.
rewrite /derive/=.
rewrite -limZl_tmp//.
rewrite scalerfctE.
under [F in fmap F]boolp.funext => h.
  rewrite scalerA -invfM.
  rewrite -mulr_regl mulrC -[in X in f X](scaler1 (h * v)).
  over.
apply: cvg_lim => //.
set F := (F in lim (fmap F _)).
set Fv := (Fv in fmap Fv).
rewrite (_ : Fv = F \o ( *%R^~ v)); first by [].
have : x * v @[x --> 0^'] `=>` 0^'.
  move=> X/= -[] e/= e0 bX.
  exists (e * `|v|^-1) => //=.
    by rewrite divr_gt0// normr_gt0.
  move=> x/=.
  rewrite sub0r normrN ltr_pdivlMr ?normr_gt0// -normrM => xve x0.
  apply: bX => //=; first by rewrite sub0r normrN.
  by rewrite mulf_neq0.
move/cvg_comp; apply.
exact: f_derivable1.
Qed.

(* TODO: better name *)
Lemma is_deriveEZ1 a v f df :
  v != 0 ->
  is_derive a v f df = is_derive a 1 f (v^-1 *: df).
Proof.
move=> v0.
apply: boolp.propext; split; last first.
  case=> /[dup] f_derivable1 /(derivable1W v) f_derivable.
  move/esym; rewrite eqr_scaleVrZr// => ->.
  split => //.
  by rewrite deriveEZ1.
case.
move=> /[dup] f_derivable /(derivable1WP _ _ v0) f_derivable1.
move<-; split => ////.
rewrite -eqr_scaleVrZr ?invr_eq0// invrK.
by rewrite -deriveEZ1.
Qed.

End is_deriveEZ1.
