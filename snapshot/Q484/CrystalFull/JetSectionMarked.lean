import Q484.CrystalFull.JetSectionShort
import Q484.CrystalFull.JetMarkedSection
import Q484.Height.VectorTorsion

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve

variable {Ω : Type*} [Field Ω] [CharZero Ω] (E : WeierstrassCurve.Affine Ω)

set_option maxHeartbeats 3000000 in
theorem jetSection_smooth [E.IsElliptic] :
    (2*(E.c₄/24))^3-27*(E.c₆/216)^2 ≠ 0 := by
  have h : (2*(E.c₄/24))^3-27*(E.c₆/216)^2 = E.Δ := by
    simp only [WeierstrassCurve.c₄,WeierstrassCurve.c₆,WeierstrassCurve.Δ,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  exact h.trans_ne E.isUnit_Δ.ne_zero

variable [DecidableEq Ω] {G : Type*} [AddCommGroup G]

def JetSectionRep (f : G →+ E.Point) (b : G → Ω) : Prop :=
  ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
    TraceSlopeRep E (affineCoords E (f U) false) (affineCoords E (f U) true)
      (affineCoords E (f V) false) (affineCoords E (f V) true)
      (b U-E.a₁/2) (b V-E.a₁/2) (b (U+V)-E.a₁/2)

theorem jetSection_chord_of_rep (f : G →+ E.Point) (hf : Function.Injective f)
    (b : G → Ω) (rep : JetSectionRep E f b)
    (U V : G) (hu : U ≠ 0) (hv : V ≠ 0) (hne : U ≠ V) (hn : U ≠ -V) :
    ∃ a, JetChord (jetSectionShort E (f U) (b U)) (jetSectionShort E (f V) (b V))
      (jetSectionShort E (f (U+V)) (b (U+V))) a := by
  rw [map_add]
  exact jetSection_short_chord E _ _ _ _ _ (by rw [← map_zero f]; exact hf.ne hu)
    (by rw [← map_zero f]; exact hf.ne hv) (hf.ne hne)
    (by rw [← map_neg]; exact hf.ne hn) (rep U V hu hv hne hn)

theorem jetSection_nz_of_injective (f : G →+ E.Point) (hf : Function.Injective f)
    (b : G → Ω) (U : G) (hu : (2 : ℕ) • U ≠ 0) :
    (jetSectionShort E (f U) (b U)).y ≠ 0 := by
  apply jetSection_short_nz
  rw [← map_nsmul,← map_zero f]
  exact hf.ne hu

variable {K : Type*} [Field K] [Algebra K Ω]

noncomputable def jetSection_marked [E.IsElliptic] (f : G →+ E.Point)
    (hf : Function.Injective f) (b : G → Ω) (rep : JetSectionRep E f b)
    (D : Derivation K Ω Ω) (ι : PowerSeries K →+* Ω) (inj : Function.Injective ι)
    (diff : ∀ g, D (ι g) = ι (PowerSeries.derivative g))
    (x y z c B α β : PowerSeries K) (hc : ι c = E.c₄/24) (hB : ι B = E.c₆/216)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (cop : Nat.Coprime m n)
    (T S : G) (hT : n • T = 0) (hS : m • S = 0) (ht : T ≠ 0) (hs : S ≠ 0)
    (hx : ι x = affineCoords E (f T) false + E.b₂/12)
    (hy : ι y = 2*affineCoords E (f T) true + E.a₁*affineCoords E (f T) false + E.a₃)
    (hb : ι z = b T)
    (dA : D (2*ι c) = -4*ι α*(2*ι c)-6*ι β*ι B)
    (dB : D (ι B) = -6*ι α*ι B-ι β*(2*ι c)^2/3) :
    JetMarkedSection K Ω G x y z c B α β where
  D := D
  ι := ι
  inj := inj
  diff := diff
  smooth := by rw [hc,hB]; exact jetSection_smooth E
  P U := jetSectionShort E (f U) (b U)
  curve U hu := by
    rw [hc,hB]
    exact jetSection_short_curve E _ _ (by rw [← map_zero f]; exact hf.ne hu)
  chord := jetSection_chord_of_rep E f hf b rep
  nz := jetSection_nz_of_injective E f hf b
  n := n
  m := m
  hn := hn
  hm := hm
  hc := cop
  T := T
  S := S
  hT := hT
  hS := hS
  ht := ht
  hs := hs
  hx := hx
  hy := hy
  hb := hb
  dA := dA
  dB := dB

end Q484.CrystalFull
