import Q484.ReceivingFull.MixedGridClose
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

theorem mixed_places {K F L T : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

    {N : ℕ} [NeZero N]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (z : vectorPoints E T L)
    (b : Fin n ⊕ T → ZMod N) (v : Fin n ⊕ T → L)
    (zero : ep 0 = 0)
    (hz : ∀ j : ℕ, (j • z).1 = ep (((j : L) / N) • (v ∘ Sum.inl)))
    (shift : ∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
      j • z + receivingVector E T σ (label (u + j • b)))
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    {Kv : Type} [NormedField Kv] (embed : F →+* Kv) (φ : Kv →+* L)
    (iso : Isometry φ) (compat : ∀ a, φ (embed a) = σ a)
    (point : Fin n ⊕ T → Kv) (hpoint : φ ∘ point = v)
    (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (bad : Finset (FullGrid (Fin n ⊕ T) N))
    (goodRows : ∀ x ∉ bad, ∀ a : Option (Fin n ⊕ T),
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock 0 label x a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock 0 label (markAddEquiv b x) a)).1 ∧
      rowBound E C.U C.coord H (receivingVector E T σ (gridBlock Q label x a)).1)
    {U : Type} (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (bits d A J : ℕ)
    (hq : ∀ u m, ‖σ ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
    (hdeg : ∀ u, (q u).totalDegree ≤ d) :
    let P := fun u y j => mixedGridPolynomial e h C D label y A J (q u) j
    let a := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q u)
      (mixedCoordinates e h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map e)).1))
    let B := (2:ℝ)^bits * (max 1 H) ^ d / δ ^ J
    let ev := (MvPolynomial.eval point).comp (MvPolynomial.map embed)
    ∀ u x, x ∉ bad → ∀ j, (∑ i, j i) ≤ J →
      ‖embed (a u x j) - ev (P u (markAddEquiv b x) j)‖ ≤ B * (1/2 : ℝ) ^ (A+1) ∧
      ‖ev (P u (markAddEquiv b x) j)‖ ≤ B := by
  intro P a B ev u x hx j hj
  have hn (t : Kv) : ‖φ t‖ = ‖t‖ := by
    simpa only [map_zero, dist_zero_right] using iso.dist_eq t 0
  have hc : φ.comp embed = σ.toRingHom := RingHom.ext compat
  have he (p : MvPolynomial (Fin n ⊕ T) F) :
      φ (ev p) = eval v (MvPolynomial.map σ.toRingHom p) := by
    rw [show ev p = eval point (MvPolynomial.map embed p) by rfl,
      MvPolynomial.eval_map, MvPolynomial.eval_map, eval₂_comp_left, hc, hpoint]
  have hle : (2:ℝ)^bits * (max 1 H) ^ (q u).totalDegree / δ ^ J ≤ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left 1 H) (hdeg u)) (by positivity)) (by positivity)
  have hp := mixed_grid_close ctrl hD τ σ e h label Q z b v zero hz shift add hd hd1 hv x
    (ht x.1) (goodRows x hx) (q u) (hq u) A J j hj
  constructor
  · rw [← hn, map_sub, he, compat]
    exact hp.1.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · rw [← hn,he]
    exact hp.2.trans hle

#print axioms mixed_places
end Q484.ReceivingFull
