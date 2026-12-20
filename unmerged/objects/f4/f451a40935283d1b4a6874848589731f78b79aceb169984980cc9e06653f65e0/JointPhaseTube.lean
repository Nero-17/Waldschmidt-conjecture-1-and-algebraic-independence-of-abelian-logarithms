import Q484.Readout.SectionDirection
import Q484.Readout.GridJetValues
import Q484.FourierCut.CoordinateBall

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.FourierCut
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem joint_column_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) {n : ℕ} (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ {T : Type} [Fintype T] (x : T → fieldRows E.total F)
        (hx : ∀ b, (x b).toMul.left (⊥ : PrimeSpectrum F) ∈ C.U),
      ∃ R : ℝ, 0 < R ∧ ∀ b u (w : Fin n → ℂ), ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C D (x b) (hx b) (C.coord u) k) *
          ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) (x b) +
            exp ((baseCoordinates ℂ c good).symm w))) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro _ σ exp he T _ x hx
  have hall : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ b u,
      HasSum (fun k => σ (sectionJet C D (x b) (hx b) (C.coord u) k) *
        ∏ j, w j ^ k j)
        (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) (x b) +
          exp ((baseCoordinates ℂ c good).symm w))) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun u => ?_
    obtain ⟨r,hr,hs⟩ := sectionJet_hasSum C he (baseCoordinates ℂ c good) D hD σ
      (x b) (hx b) (C.coord u)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with w hw
    exact hs w (by simpa using hw)
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨R,hR,fun b u w hw => h (y := w) (by simpa using hw) b u⟩

theorem joint_four_columns {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : Bool → AbelianVariety K} {E : ∀ s, VectorExtension (A s)} {ρ : Type} [Fintype ρ]
    {base : ∀ s, fieldSource K ⟶ (E s).total}
    (C : ∀ s, RegularChart (E s).total (base s) ρ)
    (hU : ∀ s, IsAffineOpen (C s).U) (c : ∀ s, (E s).parameters (Fin 2))
    (good : ∀ s, chartGood (c s)) :
    ∃ D : ∀ s, Fin 2 → Γ((E s).total.left, (C s).U) → Γ((E s).total.left, (C s).U),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : ∀ s, lieSpace (ambientBase (E s).total ℂ) (baseOrigin ℂ (E s).origin) →+
          fieldRows (E s).total ℂ), (∀ s, complexExponential (E s) (exp s)) →
      ∀ (x : ∀ s, Fin 2 → fieldRows (E s).total F)
        (hx : ∀ s b, (x s b).toMul.left (⊥ : PrimeSpectrum F) ∈ (C s).U),
      ∃ R : ℝ, 0 < R ∧ ∀ s b u (w : Fin 2 → ℂ), ‖w‖ < R →
        HasSum (fun k => σ (sectionJet (C s) (D s) (x s b) (hx s b) ((C s).coord u) k) *
          ∏ j, w j ^ k j)
          (sectionAt (C s) ((C s).coord u) (restrictPoints (E s).total (embeddingArrow σ) (x s b) +
            exp s ((baseCoordinates ℂ (c s) (good s)).symm w))) := by
  choose D hD using fun s => joint_column_chart (F := F) (E := E s)
    (C s) (hU s) (c s) (good s)
  refine ⟨D,?_⟩
  intro _ σ exp he x hx
  choose R hR hs using fun s => hD s σ (exp s) (he s) (x s) (hx s)
  refine ⟨min (R true) (R false),lt_min (hR _) (hR _),?_⟩
  intro s b u w hw
  cases s
  · exact hs false b u w (lt_of_lt_of_le hw (min_le_right _ _))
  · exact hs true b u w (lt_of_lt_of_le hw (min_le_left _ _))

end Q484.CrystalFull
