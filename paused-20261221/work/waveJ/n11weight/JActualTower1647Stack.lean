import JActualTower1615Projection
namespace Q484.Curve.Tower1610
open Module
universe u v
private theorem rowBasis {L : Type*} [Field L] {ρ : Type v} {r : ℕ}
    (x : ρ → Fin r → L) :
    let S := Submodule.span L (Set.range x)
    ∃ (J : Type v) (b : Basis J L S) (a : J → ρ), ∀ j, (b j).val = x (a j) := by
  classical
  intro S
  let y : ρ → S := fun i => ⟨x i, Submodule.subset_span ⟨i,rfl⟩⟩
  have hy : Submodule.span L (Set.range y) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z.val ∈ Submodule.map S.subtype (Submodule.span L (Set.range y)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact z.property
    obtain ⟨w,hw,he⟩ := hz
    exact (show w = z from Subtype.ext he) ▸ hw
  obtain ⟨J,a,_,hs,hi⟩ := exists_linearIndependent' L y
  let b := Basis.mk hi (hs.trans hy).ge
  refine ⟨J,b,a,?_⟩
  intro j
  simp [b,y]

variable {F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K] [CharZero F]

theorem stackedGraph {ι : Type*} [Fintype ι] (r a : ι → ℕ)
    (ρ : ι → Type v)
    (M : ∀ i, Matrix (Fin (r i)) (Fin (a i - r i)) L)
    (generic : AlgebraicIndependent F (fun z : Σ i, Fin (r i) × Fin (a i - r i) =>
      M z.1 z.2.1 z.2.2))
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : K) (ht : D t = 1)
    (x : ∀ i, ρ i → Fin (r i) → K) (y : ∀ i, ρ i → Fin (a i - r i) → K)
    (hy : ∀ i k j, algebraMap K L (y i k j) =
      ∑ p, algebraMap K L (x i k p) * M i p j) :
    (∑ i, finrank L (Submodule.span L
      (Set.range fun k p => algebraMap K L (x i k p))) * (a i - r i)) ≤ 1 := by
  classical
  let X := fun i k p => algebraMap K L (x i k p)
  let S := fun i => Submodule.span L (Set.range (X i))
  choose J b sel hb using fun i => rowBasis (X i)
  exact graphIncidence r a S J b M generic hk D t ht
    (fun i k => x i (sel i k)) (fun i k => y i (sel i k))
    (fun i k p => congrFun (hb i k) p) (fun i k => hy i (sel i k))

#print axioms stackedGraph
end Q484.Curve.Tower1610
