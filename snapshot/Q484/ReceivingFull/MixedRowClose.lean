import Q484.ReceivingFull.MixedSeries
import Q484.ReceivingFull.MixedClose

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem mixed_row_close {K F L T : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ M : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : F) (X Y : Option (Fin dim) → E.ambientPoints F) (v : Fin n ⊕ T → L)
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (X none) =
      receivingPoints E σ (Y none) + ep (fun i => σ x * v (.inl i)))
    (fixed : ∀ c, X (some c) = Y (some c))
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : ‖σ x‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (rx : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (X j)))
    (ry : ∀ j, rowBound E C.U C.coord H (receivingPoints E σ (Y j)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    let P := mixedDiscJet e h x A J (letterCoeff q (mixedCoordinates e h C D x Y)) j
    let a := letterCoeff q (mixedCoordinates e h C D x X) j
    let B := M * (max 1 H) ^ q.totalDegree / δ ^ J
    ‖σ a - eval v (MvPolynomial.map σ.toRingHom P)‖ ≤ B * (1/2 : ℝ) ^ (A+1) ∧
    ‖eval v (MvPolynomial.map σ.toRingHom P)‖ ≤ B := by
  choose hx hsx using fun j => mixedRowControl ctrl hD τ σ (X j) (rx j)
  choose hy hsy using fun j => mixedRowControl ctrl hD τ σ (Y j) (ry j)
  have hm : receivingPoints E σ (X none) =
      receivingPoints E σ (Y none) + ep (fun i => σ x * (v ∘ e) (e.symm (.inl i))) := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using marked
  exact mixed_eval_close e h C D σ.toRingHom q x Y X v hd hd1 (le_max_left 1 H) hy hx ht hv
    (fun r t m => (((hsy r).choose_spec t).1 m).trans (le_max_right 1 H))
    (fun r t m => (((hsx r).choose_spec t).1 m).trans (le_max_right 1 H)) hq
    (mixedOffsetSeries e h E C D σ ep X Y hx hy (σ x) (v ∘ e) zero hm fixed hd ht
      (fun i => hv (e i)) add hsx hsy) A J j hj

#print axioms mixed_row_close
end Q484.ReceivingFull
