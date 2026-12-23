import Q484.Division.Fields

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K : Type} [Field K] [NumberField K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {Idx V : Type} [Fintype Idx] [AddCommGroup V] [Module ℂ V]

/- Specialize to a fixed level without changing the multiple chosen on the local chart.
The exceptional set need not avoid the marked prime. -/
set_option maxHeartbeats 1600000 in
theorem u3Division (E : VectorExtension A) (x : E.points) (m N : ℕ)
    (hm : 0 < m) (hN : 0 < N) (hMilne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ (m • x)) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ fieldRows E.total ℂ)
    (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    let R := restrictPoints E.total (fieldPointArrow K Ω) (m • x)
    0 < m ∧
    (∀ (j : ℕ) (a : fieldRows A.variety Ω), N • a = E.project _ (j • R) →
      ∃! Y : fieldRows E.total Ω, N • Y = j • R ∧ E.project _ Y = a) ∧
    ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
      IsGalois K L ∧ Module.finrank K L ≤ N ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1) ∧
      unramifiedOutside K L (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ L : ℝ) + rootDiscr L ≤
        divisionBoundConstant K S * (N : ℝ) ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1 + 1) ∧
      (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
      (∃ Q, N • towerPoints K L Ω E.total Q = R) ∧
      ∀ (j : ℕ) (Y : fieldRows E.total Ω), N • Y = j • R →
        ∃ y, towerPoints K L Ω E.total y = Y := by
  intro R
  refine ⟨hm, fun j a ha => lift_division_unique E (fieldSpecMap K Ω) hN (j • R) a ha, ?_⟩
  obtain ⟨L, nf, hf, hn, rows, roots, deg, ram, disc⟩ :=
    division_fields Ω E (m • x) (fun _ => N) (Eventually.of_forall fun _ => hN)
      hMilne S hS hgood hFW e exp onto ker
  obtain ⟨r, ⟨ht, _, Q, hQ⟩, hz, hd, hu, hb⟩ :=
    (rows.and (roots.and (deg.and (ram.and disc)))).exists
  haveI : FiniteDimensional K (L r) := hf r
  haveI : Normal K (L r) := hn r
  have hg : IsGalois K (L r) := by constructor
  refine ⟨L r, nf r, hg, hd, hu, hb, hz, ⟨Q, hQ⟩, ?_⟩
  intro j Y hY
  have hzero : N • (Y - j • towerPoints K (L r) Ω E.total Q) = 0 := by
    rw [smul_sub, smul_comm N j, hQ, hY]
    exact sub_self _
  obtain ⟨t, ht'⟩ := ht _ hzero
  exact ⟨t + j • Q, by rw [map_add, map_nsmul, ht', sub_add_cancel]⟩

end Q484.Division
