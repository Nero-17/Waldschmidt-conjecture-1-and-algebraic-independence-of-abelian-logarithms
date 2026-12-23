import U29PairedTraceFactors
import Q484.Tensor.AssignedChain

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def coeffConj29 : GaussianInt[X] →+* GaussianInt[X] :=
  Polynomial.mapRingHom (starRingEnd GaussianInt)

private theorem coeffConj29_apply (p : GaussianInt[X]) (n : ℕ) :
    (coeffConj29 p).coeff n = star (p.coeff n) := by
  change (p.map (starRingEnd GaussianInt)).coeff n = _
  simp only [Polynomial.coeff_map,starRingEnd_apply]

private theorem coeffConj29_X : coeffConj29 X = X :=
  Polynomial.map_X (starRingEnd GaussianInt)

private theorem mulConj29 {α β γ : Type} [Fintype β]
    {U V : Matrix α β GaussianInt[X]} {P Q : Matrix β γ GaussianInt[X]}
    (hu : ∀ i j, V i j = coeffConj29 (U i j))
    (hp : ∀ i j, Q i j = coeffConj29 (P i j)) :
    ∀ i j, (V * Q) i j = coeffConj29 ((U * P) i j) := by
  intro i j
  simp only [Matrix.mul_apply,hu,hp,map_sum,_root_.map_mul]

private theorem chainConj29 {α : Type} [Fintype α] [DecidableEq α]
    (U V : ℕ → Matrix α α GaussianInt[X]) (s : ℕ)
    (h : ∀ i < s, ∀ u v, V i u v = coeffConj29 (U i u v)) :
    ∀ u v, polynomialChain V s u v = coeffConj29 (polynomialChain U s u v) := by
  induction s with
  | zero =>
    intro u v
    by_cases he : u = v <;> simp [polynomialChain,Matrix.one_apply,he]
  | succ s ih =>
    rw [polynomialChain, polynomialChain]
    exact mulConj29 (h s (Nat.lt_succ_self _))
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem u29_assigned_sum_conjugate {T I H : Type} [Fintype T]
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    {A ρ s d t : ℕ} (ι : T → T) (hi : Function.Involutive ι)
    (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (left : T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (right : T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (weight : T → ℂ)
    (hc : ∀ z i a j, blocks (ι z) i a j = (blocks z i a j).map (starRingEnd ℂ))
    (hp : ∀ z i a, P (ι z) i a = (P z i a).map (starRingEnd ℂ))
    (hq : ∀ z i a, Q (ι z) i a = (Q z i a).map (starRingEnd ℂ))
    (hl : ∀ z, left (ι z) = (left z).map (starRingEnd ℂ))
    (hr : ∀ z, right (ι z) = (right z).map (starRingEnd ℂ))
    (hw : ∀ z, weight (ι z) = star (weight z))
    (F : ℂ → GaussianInt[X]) (hf : ∀ z n, (F (star z)).coeff n = star ((F z).coeff n))
    (b : ℕ) :
    let c' := fun z (i : Fin s) a j => (blocks z i.val a j).map (fun w => F w * X^b)
    let P' := fun z (i : Fin s) a => (P z i.val a).map F
    let Q' := fun z (i : Fin s) a => (Q z i.val a).map F
    let L' := fun z => (left z).map F
    let R' := fun z => (right z).map F
    let q := fun z => F (weight z)
    let term := fun z => assignedChain (t:=t) (c' z) (P' z) (Q' z) (q z) (L' z) (R' z)
    let p := fun e : ChainEntries s d t => ∑ z : T, term z e
    (∀ z e n, (term (ι z) e).coeff n = star ((term z e).coeff n)) ∧
      ∀ e n, ((p e).coeff n).im = 0 ∧
        ∀ shift : ℕ, gaussianRealCoeff shift (p e) ((n : ℤ) - shift) = ((p e).coeff n).re := by
  intro c' P' Q' L' R' q term p
  have fstar (w : ℂ) : F (star w) = coeffConj29 (F w) := by
    apply Polynomial.ext
    intro n
    exact (hf w n).trans (coeffConj29_apply _ _).symm
  have hm {α β : Type} (U V : Matrix α β ℂ) (h : V = U.map (starRingEnd ℂ)) :
      ∀ i j, V.map F i j = coeffConj29 (U.map F i j) := by
    subst V
    intro i j
    exact fstar (U i j)
  let M := fun z => assignedStation (c' z) (P' z) (Q' z)
  have station (z : T) (w : Fin s → Fin 2) (i : ℕ) (hs : i < s) :
      ∀ u v, M (ι z) w i u v = coeffConj29 (M z w i u v) := by
    let j : Fin s := ⟨i,hs⟩
    let a := w j
    have pq : ∀ u v, (P' (ι z) j a * Q' (ι z) j a) u v =
        coeffConj29 ((P' z j a * Q' z j a) u v) :=
      mulConj29 (hm _ _ (hp z j.val a)) (hm _ _ (hq z j.val a))
    have block (l : Fin A) (x y : H) :
        c' (ι z) j a l x y = coeffConj29 (c' z j a l x y) := by
      unfold c'
      rw [hc]
      change F (star (blocks z j.val a l x y)) * X^b =
        coeffConj29 (F (blocks z j.val a l x y) * X^b)
      rw [fstar,_root_.map_mul,_root_.map_pow,coeffConj29_X]
    intro u v
    change assignedStation (c' (ι z)) (P' (ι z)) (Q' (ι z)) w j.val u v =
      coeffConj29 (assignedStation (c' z) (P' z) (Q' z) w j.val u v)
    simp only [assignedStation,stationAtBit_val,assignedPolynomial,Matrix.of_apply,
      _root_.map_add]
    by_cases h : u.1 = v.1 ∧ u.2.1 = v.2.1
    · rw [if_pos h,if_pos h]
      exact congrArg₂ (· + ·) (block _ _ _) (pq _ _)
    · rw [if_neg h,if_neg h,_root_.map_zero]
      exact congrArg (fun x => 0 + x) (pq u v)
  have paired (z : T) (e : ChainEntries s d t) : term (ι z) e = coeffConj29 (term z e) := by
    have scalar : q (ι z) = coeffConj29 (q z) := by unfold q; rw [hw,fstar]
    unfold term assignedChain weightedChain
    rw [scalar,_root_.map_mul,map_prod]
    apply congrArg (fun x => coeffConj29 (q z) * x)
    refine Finset.prod_congr rfl fun k _ => ?_
    have chain := chainConj29 (M z ((e k).1 0)) (M (ι z) ((e k).1 0)) s
      (station z ((e k).1 0))
    exact mulConj29 (mulConj29 (hm _ _ (hl z)) chain) (hm _ _ (hr z))
      ((e k).1 2,(e k).2 1) ((e k).1 1,(e k).2 0)
  refine ⟨fun z e n => ?_,?_⟩
  · rw [paired,coeffConj29_apply]
  intro e n
  have fixed : coeffConj29 (p e) = p e := by
    unfold p
    rw [map_sum]
    simp_rw [← paired]
    exact Equiv.sum_comp (hi.toPerm ι) (fun z => term z e)
  have hcoeff : star ((p e).coeff n) = (p e).coeff n :=
    (coeffConj29_apply _ _).symm.trans (congrArg (fun f : GaussianInt[X] => f.coeff n) fixed)
  have him := congrArg (fun z : GaussianInt => z.im) hcoeff
  change -((p e).coeff n).im = ((p e).coeff n).im at him
  refine ⟨by omega,fun shift => ?_⟩
  simp [gaussianRealCoeff]

#print axioms u29_assigned_sum_conjugate
end
end Q484.Unnumbered20
