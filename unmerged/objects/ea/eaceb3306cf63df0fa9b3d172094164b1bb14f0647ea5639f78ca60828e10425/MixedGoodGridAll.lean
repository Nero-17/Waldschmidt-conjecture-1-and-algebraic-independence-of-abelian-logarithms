import Q484.MixedFull.MixedGoodGrid
import Q484.Mixed.UniformChart
open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Main

set_option maxHeartbeats 1800000

theorem mixed_good_grid_all {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) (R₀ : E.points) (hR₀ : DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R₀).toMul)) :
    ∃ C : ℕ, ∀ {d N : ℕ} [NeZero N] (_ : d = 2*g) (_ : ¬ p ∣ N)
      {T : Type} [Fintype T] (D : IntermediateField K Ω) (σ : D →ₐ[K] L)
      (label : (Fin d ⊕ T → ZMod N) →+ vectorPoints E T D)
      (expE : (Fin d → ℂ) →+ fieldRows E.total ℂ),
      Function.Surjective expE → (∀ z, expE z = 0 ↔ ∀ a, ∃ n : ℤ, z a = n) →
      (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w) →
      ∀ (Q : vectorPoints E T D) (z : vectorPoints E T L)
      (v : Fin d → L) (expA : (Fin d → L) → E.ambientPoints L)
      (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ),
      expA 0 = 0 →
      (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (Y + expA (t • v))) →
      ∀ (b : Fin d ⊕ T → ZMod N),
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v)) →
      (∀ (j : ℕ) x, receivingVector E T σ (j • Q + label x) =
        j • z + receivingVector E T σ (label (x + j • b))) →
      ∃ bad : Finset (FullGrid (Fin d ⊕ T) N),
        bad.card * N^2 ≤ (Fintype.card (Fin d ⊕ T) + 1) * (2*C) *
          Nat.card (FullGrid (Fin d ⊕ T) N) ∧
        ∀ x ∉ bad, ∀ a : Option (Fin d ⊕ T),
          rowBound E V X H (receivingVector E T σ (gridBlock 0 label x a)).1 ∧
          rowBound E V X H (receivingVector E T σ
            (gridBlock 0 label (Q484.General.markAddEquiv b x) a)).1 ∧
          rowBound E V X H (receivingVector E T σ (gridBlock Q label x a)).1 := by
  by_cases hg : 0 < g
  · obtain ⟨C,h⟩ := mixed_good_grid (Ω:=Ω) (p:=p) E f fw i hn g hg hdim
    refine ⟨C,?_⟩
    intro d N inst hd hp T ft D σ label expE onto
    exact h hd hp D σ label expE
  refine ⟨0,?_⟩
  intro d N inst hd hp T ft D σ label expE onto ker hl Q z v expA V J X H h0 bound b hz shift
  haveI : IsEmpty (Fin d) := by
    have : d = 0 := by omega
    rw [this]
    infer_instance
  have hs : Subsingleton (fieldRows E.total ℂ) := onto.subsingleton
  have hD : Subsingleton (E.ambientPoints D) :=
    ((complexTower_injective Ω E).comp (towerPoints_injective K D Ω E.total)).subsingleton
  obtain ⟨a,ha⟩ := hn
  obtain ⟨m,hm⟩ := hR₀.exists_mem_open (f ⁻¹ᵁ U K i).isOpen ⟨a,ha⟩
  rw [← map_zsmul] at hm
  let P := restrictPoints E.total (fieldPointArrow K D) (m • R₀)
  have hc : inChart ((projectAmbient E L 0).toMul.left ≫ f) i := by
    have he : receivingPoints E σ P = 0 := by rw [Subsingleton.elim P 0, map_zero]
    rw [← he, receiving_chart_iff]
    change (f ((E.project (fieldSource K) (m • R₀)).toMul.left
      ((fieldPointArrow K D).left (⊥ : PrimeSpectrum D)))) ∈ U K i
    rw [show (fieldPointArrow K D).left (⊥ : PrimeSpectrum D) =
      (⊥ : PrimeSpectrum K) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact hm
  have hrow (y : vectorPoints E T D) : rowBound E V X H (receivingVector E T σ y).1 := by
    change rowBound E V X H (receivingPoints E σ y.1)
    rw [Subsingleton.elim y.1 0, map_zero]
    simpa only [zero_smul,h0,zero_add] using
      bound 0 (smul_zero N) hc 0 (by simp)
  exact ⟨∅,by simp,fun x _ j => ⟨hrow _,hrow _,hrow _⟩⟩

end Q484.Mixed


