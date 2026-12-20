import Q484.HeightFull.LongDiskPoles
namespace Q484.HeightDisk
open PowerSeries Finset
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  (E : WeierstrassCurve K) [E.IsElliptic]

def longDiskSmall (P : E.toAffine.Point) : Prop :=
  P = 0 ∨ ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
    P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖

theorem longDiskMarks
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    {N : ℕ} (cop : ¬ p ∣ N) {A : Type} (s : Finset A)
    (f : A → E.toAffine.Point) (inj : Function.Injective f) (tors : ∀ a, N • f a = 0)
    (P : E.toAffine.Point) :
    (s.filter fun a => longDiskSmall p E (P + f a)).card ≤ 1 ∧
    ∀ D : E.toAffine.Point,
      (s.filter fun a => longDiskSmall p E (P + f a - D)).card ≤ 1 ∧
      (s.filter fun a => longDiskSmall p E (P + f a + D)).card ≤ 1 := by
  obtain ⟨_,_,_,_,H,φ,_,mem⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  have unique (Q : E.toAffine.Point) :
      (s.filter fun a => longDiskSmall p E (Q + f a)).card ≤ 1 := by
    have he : ∀ z, longDiskSmall p E z ↔ z ∈ H := fun z => (mem z).symm
    simpa only [he] using longDiskHitCard p H φ N cop Q f inj tors s
  refine ⟨unique P,fun D => ⟨?_,?_⟩⟩
  · simpa only [show ∀ a, P - D + f a = P + f a - D by intro a; abel] using unique (P-D)
  · simpa only [show ∀ a, P + D + f a = P + f a + D by intro a; abel] using unique (P+D)
#print axioms longDiskMarks
end Q484.HeightDisk
