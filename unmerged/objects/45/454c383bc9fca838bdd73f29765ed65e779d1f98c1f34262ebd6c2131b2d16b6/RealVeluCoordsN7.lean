import Q484.MixedSlots.FirstPeriodVeluCoords
import Q484.CrystalFull.Deuring72VeluPoints
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 3500000

theorem firstRealVeluCoordsN7 {K G : Type} [Field K] [DecidableEq K] [AddCommGroup G]
    (j : K →+* ℂ) (E W : WeierstrassCurve.Affine K) [E.IsElliptic] [W.IsElliptic]
    [(W.map j).IsElliptic] (a₂ : ℂ)
    (L L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : E.Point →+ G) (inj : Function.Injective ι)
    (coord : ∀ P : E.Point, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      j (affineCoords E P false) = ℘[L] z - a₂/3 ∧ j (affineCoords E P true) = ℘'[L] z / 2)
    (H : AddSubgroup E.Point) [Fintype H] [DecidableEq H]
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : H × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h)
    (exp' : ℂ →+ (W.map j).Point) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (ρ : W.Point →+ (W.map j).Point) (hρ : Function.Injective ρ)
    (embed : ∀ x y h, ρ (.some x y h) =
      .some (j x) (j y) ((W.map_nonsingular j.injective x y).mpr h))
    (uniform : ∀ z : ℂ, z ∉ L'.lattice →
      ∃ h, exp' z = .some (℘[L'] z - a₂/3) (℘'[L'] z / 2) h) :
    ∃ φ : E.Point →+ W.Point, φ.ker = H ∧
      (∀ P, P ∉ H →
        affineCoords W (φ P) false =
          (∑ h : H, affineCoords E (P+h.val) false) -
            ∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false ∧
        affineCoords W (φ P) true = ∑ h : H, affineCoords E (P+h.val) true) ∧
      ∀ P z, exp z = ι P → exp' z = ρ (φ P) := by
  classical
  let point : K → K → W.Point :=
    fun x y => if h : W.Nonsingular x y then .some x y h else 0
  have chart : ∀ u v z, z ∉ L'.lattice → j u = ℘[L'] z - a₂/3 →
      j v = ℘'[L'] z / 2 → ρ (point u v) = exp' z := by
    intro u v z hz hu hv
    have repr : ∃ h, exp' z = .some (j u) (j v) h := by
      rw [hu,hv]
      exact uniform z hz
    obtain ⟨h,eq⟩ := repr
    have valid := (W.map_nonsingular j.injective u v).mp h
    rw [show point u v = .some u v valid from dif_pos valid, embed, eq]
  obtain ⟨φ,hk,hp,comm⟩ := firstPeriodVeluCoords j
    (fun P => affineCoords E P false) (fun P => affineCoords E P true)
    a₂ L L' exp sur ker ι inj coord H wide r hr e he exp' ker' ρ hρ point chart
  refine ⟨φ,hk,?_,comm⟩
  intro P hP
  have nz : φ P ≠ 0 := by
    intro hz
    apply hP
    rw [← hk]
    exact hz
  have recover (x y : K) (eq : φ P = point x y) :
      affineCoords W (φ P) false = x ∧ affineCoords W (φ P) true = y := by
    by_cases h : W.Nonsingular x y
    · rw [eq, show point x y = .some x y h from dif_pos h]
      exact ⟨rfl,rfl⟩
    · exact (nz (eq.trans (dif_neg h))).elim
  exact recover _ _ (hp P hP)

#print axioms firstRealVeluCoordsN7
end Q484.Crystal.NeroFirstCopy
