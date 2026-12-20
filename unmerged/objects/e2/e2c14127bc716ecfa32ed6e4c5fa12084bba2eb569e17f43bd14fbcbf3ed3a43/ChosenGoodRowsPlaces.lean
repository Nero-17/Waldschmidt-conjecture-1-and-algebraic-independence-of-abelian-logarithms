import Q484.HeightFull.ChosenGoodRows
import Q484.SignedFull.ActualTailBudget
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
theorem chosenGoodRows {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) 
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

    {N : ℕ} [NeZero N]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) {W S : Type} (Kv : W → Type) [∀ w, NormedField (Kv w)]
    (embed : ∀ w, F →+* Kv w) (φ : ∀ w, Kv w →+* L)
    (iso : ∀ w, Isometry (φ w)) (σ : W → F →ₐ[K] L)
    (compat : ∀ w a, φ w (embed w a) = σ w a)
    (z : W → vectorPoints E T L) (b : W → Fin n ⊕ T → ZMod N)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (point : ∀ w, MarkParam I₀ J₀ → Kv w)
    (except : W → S → Finset (FullGrid (Fin n ⊕ T) N))
    (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (bits d J : ℕ) (hq : ∀ w u m, ‖σ w ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1) (hN : ¬ p ∣ N)
    (hrp : δ ^ (p - 1) ≤ ‖(p : L)‖)
    (χ : S → T → ℤ) (t : Fin l) (weights : S → Fin l → ℤ)
    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (shift : ∀ w (j : ℕ) u, receivingVector E T (σ w) (j • Q + label u) =
      j • z w + receivingVector E T (σ w) (label (u + j • b w)))
    (goodRows : ∀ w u, ∀ x ∉ except w u, ∀ a : Option (Fin n ⊕ T),
      rowBound E C.U C.coord H (receivingVector E T (σ w) (gridBlock 0 label x a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T (σ w) (gridBlock 0 label (markAddEquiv (b w) x) a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T (σ w) (gridBlock Q label x a)).1) :
    let arg := fun w => chartArgument row col scale (point w) ∘ idx
    let v := fun w => φ w ∘ arg w
    (∀ w i, ‖v w i‖ ≤ δ/2) →
    (∀ w (j : ℕ), (j • z w).1 = ep (((j : L) / N) • (v w ∘ Sum.inl))) →
    (∀ w (j : Fin N) i, ((j.val • z w).2.toMul i : L) =
      NormedSpace.exp (((j.val : L) / N) * v w (.inr i))) →

    let weight := fun u i => (weights u i : F)
    let Z := fun u (x : FullGrid (Fin n ⊕ T) N) => Q484.Mixed.jetConvolution
      (letterCoeff (q u) (mixedCoordinates e h C D ((x.1.val:F)/N)
        (fun i => (gridBlock Q label x (i.map e)).1)))
      (torusJet (x.1.val • Q + label x.2.1).2.toMul (χ u) (weight u))
    ∀ w u y, y ∉ except w u → ∀ j, (∑ s, j s) ≤ J →
      ‖embed w (Z u y j)‖ ≤ (2:ℝ)^bits * (max 1 H)^d / δ^J * (1/δ)^J := by
  intro arg v hv hz hexp weight Z w u y hy j hj
  have hn (x : Kv w) : ‖φ w x‖ = ‖x‖ := by
    simpa only [map_zero, dist_zero_right] using (iso w).dist_eq x 0
  rw [← hn,compat]
  refine le_trans (chosenGoodRow ctrl hD τ (σ w) e h label Q (z w) (b w) (v w) zero
    (hz w) (shift w) add hd hd1 (hv w) y (ht y.1) (goodRows w u y hy)
    (q u) (hq w u) J hp hsmall hN hrp (hexp w) (χ u) t (weights u)
    (1/δ) ((one_le_div hd).mpr hd1) (by rw [div_mul_cancel₀ _ hd.ne']) j hj) ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left (1:ℝ) H) (hdeg u))
      (by positivity)) (by positivity)) (by positivity)

#print axioms chosenGoodRows
end Q484.ReceivingFull
