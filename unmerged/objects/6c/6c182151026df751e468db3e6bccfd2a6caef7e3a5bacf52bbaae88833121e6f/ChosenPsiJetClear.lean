import Mathlib
namespace Q484.Signed.Direct
variable {R : Type*} [CommRing R]

def psiJetClear (S : Subring R) (b d : ℕ) (x : PowerSeries R) : Prop :=
  ∀ h : ℕ, (b:R)^h * (h.factorial:R)^d * PowerSeries.coeff h x ∈ S

end Q484.Signed.Direct
