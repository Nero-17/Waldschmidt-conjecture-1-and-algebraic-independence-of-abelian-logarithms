import Q484.HeightFull.VectorOddPair
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 900000

theorem vectorOddGermKernel {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (k : Fin 3) (j : standardObject A e k ⟶ standardObject A e k)
    (hj : j ≫ standardMap A e k = (standardMap A e k)⁻¹)
    (s b : ∀ r, standardObject A e r ⟶ E.total)
    (ho : VectorOddAt E e k j (s k) (b k))
    (u : ℂ →+ A.pointsOver ℂ)
    (f a : ℂ → E.ambientPoints ℂ)
    (chart : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∃ hy : (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k,
        f z = sectionValueAt E e s k (u z) hy ∧ a z = sectionValueAt E e b k (u z) hy) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ X, E.project _ X = 0 ∧
      a z = f z - X ∧ X + X = f z + f (-z) := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hn : AnalyticAt ℂ (fun t : ℂ => -t) 0 := analyticAt_id.neg
      simpa using hn.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr hz
  filter_upwards [chart,ht.eventually chart] with z h hn
  obtain ⟨hy,hf,ha⟩ := h
  simp only [map_neg] at hn
  obtain ⟨hn,hfn,_⟩ := hn
  obtain ⟨X,hX,hb,hs⟩ := vectorOddPoint E e k j hj s b ho (u z) hy hn
  exact ⟨X,hX,by rw [ha,hf,hb],by rw [hf,hfn,hs]⟩

theorem vectorOddGerm {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (k : Fin 3) (j : standardObject A e k ⟶ standardObject A e k)
    (hj : j ≫ standardMap A e k = (standardMap A e k)⁻¹)
    (s b : ∀ r, standardObject A e r ⟶ E.total)
    (ho : VectorOddAt E e k j (s k) (b k))
    (u : ℂ →+ A.pointsOver ℂ) (i : ℂ →+ E.ambientPoints ℂ)
    (kernel : ∀ x : E.ambientPoints ℂ, E.project _ x = 0 → ∃ c, i c = x)
    (f a : ℂ → E.ambientPoints ℂ)
    (chart : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ∃ hy : (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k,
        f z = sectionValueAt E e s k (u z) hy ∧ a z = sectionValueAt E e b k (u z) hy) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ x, a z = f z - i x ∧ i x + i x = f z + f (-z) := by
  filter_upwards [vectorOddGermKernel E e k j hj s b ho u f a chart] with z hz
  obtain ⟨X,hX,hb,hs⟩ := hz
  obtain ⟨x,rfl⟩ := kernel X hX
  exact ⟨x,hb,hs⟩

#print axioms vectorOddGermKernel
#print axioms vectorOddGerm
end Q484.HeightFull
