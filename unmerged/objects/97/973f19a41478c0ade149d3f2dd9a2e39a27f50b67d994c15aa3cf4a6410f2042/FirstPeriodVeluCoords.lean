import Q484.MixedSlots.ThreeShiftVelu
import Q484.MixedSlots.ThreeShiftVeluCurve

namespace Q484.MixedSlots
open Q484.MixedSlots
open scoped PeriodPair
set_option maxHeartbeats 1200000

theorem firstPeriodVeluCoords {K D G V T : Type} [AddCommGroup V] [AddCommGroup T] [Field K] [AddCommGroup D] [AddCommGroup G]
    (j : K →+* ℂ) (x y : D → K) (a₂ : ℂ)
    (L L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (inj : Function.Injective ι)
    (coord : ∀ P : D, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      j (x P) = ℘[L] z - a₂/3 ∧ j (y P) = ℘'[L] z / 2)
    (H : AddSubgroup D) [Fintype H] [DecidableEq H]
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : H × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h)
    (exp' : ℂ →+ T) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (ρ : V →+ T) (hρ : Function.Injective ρ)
    (point : K → K → V)
    (chart : ∀ u v z, z ∉ L'.lattice → j u = ℘[L'] z - a₂/3 →
      j v = ℘'[L'] z / 2 → ρ (point u v) = exp' z) :
    let X := fun P : D => (∑ h : H, x (P+h.val)) - ∑ h ∈ Finset.univ.erase (0:H), x h.val
    let Y := fun P : D => ∑ h : H, y (P+h.val)
    ∃ φ : D →+ V, φ.ker = H ∧ (∀ P, P ∉ H → φ P = point (X P) (Y P)) ∧
      ∀ P z, exp z = ι P → exp' z = ρ (φ P) := by
  intro X Y
  classical
  let f := fun P : D => if P ∈ H then (0 : V) else point (X P) (Y P)
  have comm (P : D) (z : ℂ) (hz : exp z = ι P) : ρ (f P) = exp' z := by
    by_cases hP : P ∈ H
    · rw [show f P = 0 from if_pos hP, map_zero]
      exact ((ker' z).mpr ((wide z).mp ⟨P,hP,hz.symm⟩)).symm
    rw [show f P = point (X P) (Y P) from if_neg hP]
    have away : z ∉ L'.lattice := by
      intro h
      obtain ⟨Q,hQ,eq⟩ := (wide z).mpr h
      exact hP ((inj (eq.trans hz)) ▸ hQ)
    have zero : r 0 ∈ L.lattice := (ker _).mp (by rw [hr]; exact map_zero ι)
    obtain ⟨ax,ay⟩ := threeShiftVelu L L' r e he zero a₂ z
    have tr (h : H) : j (x (P+h.val)) = ℘[L] (z+r h) - a₂/3 ∧
        j (y (P+h.val)) = ℘'[L] (z+r h) / 2 := by
      apply coord
      · intro hzero
        apply hP
        rw [eq_neg_of_add_eq_zero_left hzero]
        exact H.neg_mem h.property
      · rw [map_add,hz,hr,map_add]
    have hx : j (X P) = ℘[L'] z - a₂/3 := by
      unfold X
      rw [map_sub,map_sum,map_sum,ax]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun h _ => (tr h).1) ?_
      apply Finset.sum_congr rfl
      intro h hh
      exact (coord h.val (fun h0 => (Finset.mem_erase.mp hh).1 (Subtype.ext h0)) _ (hr h)).1
    have hy : j (Y P) = ℘'[L'] z / 2 := by
      unfold Y
      rw [map_sum,ay]
      exact Finset.sum_congr rfl fun h _ => (tr h).2
    exact chart _ _ z away hx hy
  let φ : D →+ V :=
    { toFun := f
      map_zero' := if_pos H.zero_mem
      map_add' := by
        intro P Q
        obtain ⟨z,hz⟩ := sur (ι P)
        obtain ⟨w,hw⟩ := sur (ι Q)
        apply hρ
        rw [map_add, comm P z hz, comm Q w hw, ← map_add]
        exact comm _ _ (by rw [map_add,hz,hw,map_add]) }
  refine ⟨φ,?_,fun P hp => if_neg hp,fun P z hz => (comm P z hz).symm⟩
  ext P
  change f P = 0 ↔ P ∈ H
  obtain ⟨z,hz⟩ := sur (ι P)
  constructor
  · intro h
    obtain ⟨Q,hQ,eq⟩ := (wide z).mpr ((ker' z).mp (by rw [← comm P z hz,h,map_zero]))
    exact (inj (eq.trans hz)) ▸ hQ
  · exact fun hp => if_pos hp

#print axioms firstPeriodVeluCoords

open WeierstrassCurve.Affine

theorem firstPeriodVeluChart {K : Type} [Field K] [DecidableEq K]
    (j : K →+* ℂ) (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    [ (W.map j).IsElliptic ]
    (L' : PeriodPair) (a₂ : ℂ) (exp' : ℂ →+ (W.map j).Point)
    (ρ : W.Point →+ (W.map j).Point)
    (embed : ∀ x y h, ρ (.some x y h) =
      .some (j x) (j y) ((W.map_nonsingular j.injective x y).mpr h))
    (uniform : ∀ z : ℂ, z ∉ L'.lattice →
      ∃ h, exp' z = .some (℘[L'] z - a₂/3) (℘'[L'] z / 2) h) :
    ∃ point : K → K → W.Point,
      (∀ x y h, point x y = .some x y h) ∧
      ∀ u v z, z ∉ L'.lattice → j u = ℘[L'] z - a₂/3 →
        j v = ℘'[L'] z / 2 → ρ (point u v) = exp' z := by
  classical
  let point : K → K → W.Point :=
    fun x y => if h : W.Nonsingular x y then .some x y h else 0
  have val (x y : K) (h : W.Nonsingular x y) : point x y = .some x y h := by
    simp [point,h]
  refine ⟨point,val,?_⟩
  intro u v z hz hu hv
  have repr : ∃ h, exp' z = .some (j u) (j v) h := by
    rw [hu,hv]
    exact uniform z hz
  obtain ⟨h,eq⟩ := repr
  rw [val u v ((W.map_nonsingular j.injective u v).mp h), embed, eq]

#print axioms firstPeriodVeluChart
end Q484.MixedSlots
