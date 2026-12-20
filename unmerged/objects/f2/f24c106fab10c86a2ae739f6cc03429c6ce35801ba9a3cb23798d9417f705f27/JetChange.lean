import Mathlib
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

theorem jetMap_partial (φ : R →+* S) (j : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map φ (pderiv j f) = pderiv j (MvPowerSeries.map φ f) := by
  ext d
  simp only [coeff_map,coeff_pderiv,map_mul,map_add,map_natCast,map_one]

def JetChange (A : Subring R) (φ : A →+* K) (f : MvPowerSeries σ R)
    (g : MvPowerSeries σ K) : Prop :=
  ∃ q : MvPowerSeries σ A, MvPowerSeries.map A.subtype q = f ∧ MvPowerSeries.map φ q = g

namespace JetChange
variable {A : Subring R} {φ : A →+* K} {f f' : MvPowerSeries σ R} {g g' : MvPowerSeries σ K}

theorem of_coeff (h : ∀ d, ∃ a : A, (a:R) = coeff d f ∧ φ a = coeff d g) :
    JetChange A φ f g := by
  choose a ha hb using h
  refine ⟨a,?_,?_⟩
  · ext d
    rw [coeff_map]
    exact ha d
  · ext d
    rw [coeff_map]
    exact hb d

theorem unique (h : JetChange A φ f g) (h' : JetChange A φ f g') : g = g' := by
  obtain ⟨q,eq,rfl⟩ := h
  obtain ⟨q',eq',rfl⟩ := h'
  have e : q = q' := by
    ext d
    apply Subtype.ext
    have hh := congrArg (coeff d) (eq.trans eq'.symm)
    rw [coeff_map,coeff_map] at hh
    exact hh
  rw [e]

theorem partial (h : JetChange A φ f g) (j : σ) :
    JetChange A φ (pderiv j f) (pderiv j g) := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact ⟨pderiv j q,jetMap_partial _ _ _,jetMap_partial _ _ _⟩

theorem const (a : A) :
    JetChange A φ (C (σ := σ) (a:R)) (C (φ a)) := by
  exact ⟨C a,by simp,by simp⟩

theorem add (h : JetChange A φ f g) (h' : JetChange A φ f' g') :
    JetChange A φ (f+f') (g+g') := by
  obtain ⟨q,rfl,rfl⟩ := h
  obtain ⟨r,rfl,rfl⟩ := h'
  exact ⟨q+r,map_add _ _ _,map_add _ _ _⟩

theorem sub (h : JetChange A φ f g) (h' : JetChange A φ f' g') :
    JetChange A φ (f-f') (g-g') := by
  obtain ⟨q,rfl,rfl⟩ := h
  obtain ⟨r,rfl,rfl⟩ := h'
  exact ⟨q-r,map_sub _ _ _,map_sub _ _ _⟩

theorem mul (h : JetChange A φ f g) (h' : JetChange A φ f' g') :
    JetChange A φ (f*f') (g*g') := by
  obtain ⟨q,rfl,rfl⟩ := h
  obtain ⟨r,rfl,rfl⟩ := h'
  exact ⟨q*r,map_mul _ _ _,map_mul _ _ _⟩

theorem six : JetChange A φ (6 : MvPowerSeries σ R) 6 :=
  ⟨6,map_ofNat _ _,map_ofNat _ _⟩

end JetChange
end Q484.CrystalFull
