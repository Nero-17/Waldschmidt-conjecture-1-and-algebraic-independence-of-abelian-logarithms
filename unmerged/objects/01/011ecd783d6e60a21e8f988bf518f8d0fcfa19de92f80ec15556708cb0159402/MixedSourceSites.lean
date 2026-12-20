import Q484.ChartPhysical.MixedSourceBalls
import Q484.FourierCut.GridThickening
import Q484.Readout.GridComplete
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem mixed_source_sites
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : Fin 2 → (A.variety.left ⟶ space Idx K)) (i : Fin 2 → Idx)
    (hi : ∀ j, f j ⁻¹ᵁ U K (i j) ≠ ⊥)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      0 < N ∧ 0 < eta ∧ eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe)) Sᶜ) ∧
        (∀ y ∈ S, ∀ a, eta ≤ y a ∧ y a ≤ 1 - eta) ∧
        ∀ y ∈ S, ∀ a : Option (Fin dim), ∀ j : Fin 2,
          eta ≤ projectiveNorm (projectPoint E (f j)
            (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
              if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) (i j) := by
  classical
  have hd : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (ιe.symm (.inl ())).isLt
  let lift := mixedSourceLift e ιe basis U₀
  have hsur (a) : Function.Surjective (lift a) := by
    intro v
    let read : Letter (Fin n ⊕ T) → ℂ
      | .inl _ => 0
      | .inr (.inl (.inl i)) => v i
      | .inr (.inr (.inl i, _)) => v i
      | _ => 0
    let y := read ∘ ιe
    refine ⟨y, basis.injective ?_⟩
    change basis (mixedSourceLift e ιe basis U₀ a y) = basis v
    rw [mixedSourceLift_apply]
    have hb : y ∘ mixedBlock e (mixedDirectionIndex e ιe) a = v := by
      funext i
      cases a with
      | none => simp [y, mixedDirectionBlock_none, read]
      | some j => simp [y, mixedDirectionBlock_some, read]
    have hy : y ((mixedDirectionIndex e ιe).symm (.inl ())) = 0 := by
      simp [y, mixedDirectionIndex_mark, read]
    simp [hb, hy]
  let F := fun (a : Option (Fin dim)) (j : Fin 2) (y : Fin l → ℝ) =>
    projectiveNorm (projectPoint E (f j) (exp (basis (lift a (complexify y))))) (i j)
  obtain ⟨c,cap,hc,_,hh⟩ := option_site_geometry F hd (fun a j =>
    lift_projective_count hexp hs basis.symm hd (lift a) (hsur a) (f j) (i j) (hi j))
  filter_upwards [grid_margin h l ((dim+1)*2) power (by omega) c cap hc] with b hb
  filter_upwards [hb] with j hj
  intro R N eta
  obtain ⟨W,Z,hn,hw,ht,he₀,hm₀,he,hle,_,hz,hcap,hscale₀⟩ := hj
  refine ⟨hn,he,hle,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hh N W eta hn hw ht he₀ hm₀ Z _ eta he hz hcap hscale₀
  let q : FullGrid (Fin n ⊕ T) N ≃ (Fin l → Fin N) :=
    (fullGridEquiv _ N).trans (Equiv.arrowCongr ιe.symm (Equiv.refl _))
  refine ⟨bad.map q.symm.toEmbedding,S,?_,?_,hbox,?_⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    exact hcard
  · intro x hx
    apply hsep (q x)
    intro hx'
    exact hx (Finset.mem_map.mpr ⟨q x,hx',q.symm_apply_apply x⟩)

  intro y hy a j₀
  simpa only [F, lift, mixedSourceLift_apply] using hf y hy a j₀

theorem mixed_source_sites_pair {Jdx : Type} [Fintype Jdx]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    (g : A.variety.left ⟶ space Jdx K) (j₀ : Jdx) (hj₀ : g ⁻¹ᵁ U K j₀ ≠ ⊥)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      0 < N ∧ 0 < eta ∧ eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe)) Sᶜ) ∧
        (∀ y ∈ S, ∀ a, eta ≤ y a ∧ y a ≤ 1 - eta) ∧
        (∀ y ∈ S, ∀ a : Option (Fin dim),
          eta ≤ projectiveNorm (projectPoint E f
            (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
              if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) i) ∧
        ∀ y ∈ S, ∀ a : Option (Fin dim),
          eta ≤ projectiveNorm (projectPoint E g
            (exp (basis (complexify y ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
              if a = none then complexify y ((mixedDirectionIndex e ιe).symm (.inl ())) • U₀ else 0))) j₀ := by
  classical
  have hd : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (ιe.symm (.inl ())).isLt
  let lift := mixedSourceLift e ιe basis U₀
  have hsur (a) : Function.Surjective (lift a) := by
    intro v
    let read : Letter (Fin n ⊕ T) → ℂ
      | .inl _ => 0
      | .inr (.inl (.inl i)) => v i
      | .inr (.inr (.inl i, _)) => v i
      | _ => 0
    let y := read ∘ ιe
    refine ⟨y, basis.injective ?_⟩
    change basis (mixedSourceLift e ιe basis U₀ a y) = basis v
    rw [mixedSourceLift_apply]
    have hb : y ∘ mixedBlock e (mixedDirectionIndex e ιe) a = v := by
      funext i
      cases a with
      | none => simp [y, mixedDirectionBlock_none, read]
      | some j => simp [y, mixedDirectionBlock_some, read]
    have hy : y ((mixedDirectionIndex e ιe).symm (.inl ())) = 0 := by
      simp [y, mixedDirectionIndex_mark, read]
    simp [hb, hy]
  let F := fun (a : Option (Fin dim)) (j : Fin 2) (y : Fin l → ℝ) =>
    if j = 0 then projectiveNorm (projectPoint E f (exp (basis (lift a (complexify y))))) i
    else projectiveNorm (projectPoint E g (exp (basis (lift a (complexify y))))) j₀
  obtain ⟨c,cap,hc,_,hh⟩ := option_site_geometry F hd (by
    intro a j
    by_cases hj : j = 0
    · simp only [F, if_pos hj]
      exact lift_projective_count hexp hs basis.symm hd (lift a) (hsur a) f i hi
    · simp only [F, if_neg hj]
      exact lift_projective_count hexp hs basis.symm hd (lift a) (hsur a) g j₀ hj₀)
  filter_upwards [grid_margin h l ((dim+1)*2) power (by omega) c cap hc] with b hb
  filter_upwards [hb] with j hj
  intro R N eta
  obtain ⟨W,Z,hn,hw,ht,he₀,hm₀,he,hle,_,hz,hcap,hscale₀⟩ := hj
  refine ⟨hn,he,hle,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hh N W eta hn hw ht he₀ hm₀ Z _ eta he hz hcap hscale₀
  let q : FullGrid (Fin n ⊕ T) N ≃ (Fin l → Fin N) :=
    (fullGridEquiv _ N).trans (Equiv.arrowCongr ιe.symm (Equiv.refl _))
  refine ⟨bad.map q.symm.toEmbedding,S,?_,?_,hbox,?_⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    exact hcard
  · intro x hx
    apply hsep (q x)
    intro hx'
    exact hx (Finset.mem_map.mpr ⟨q x,hx',q.symm_apply_apply x⟩)

  constructor
  · intro y hy a
    simpa only [F, if_pos (rfl : (0 : Fin 2) = 0), lift, mixedSourceLift_apply] using hf y hy a 0
  · intro y hy a
    simpa only [F, if_neg (show (1 : Fin 2) ≠ 0 by decide), lift, mixedSourceLift_apply] using hf y hy a 1

end Q484.ChartPhysical

