import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.CrystalFull
open Q484.Crystal

variable {G : Type*} [AddGroup G] {m n : ℕ} {S T : G}

theorem jetTorsionAvoid (hT : n • T = 0) (hS : m • S = 0) (hs : S ≠ 0)
    (hc : Nat.Coprime m n) (j : ℕ) :
    S + j • T ≠ 0 ∧ S + j • T ≠ T ∧ S + j • T ≠ -T := by
  obtain ⟨h₁,h₂,h₃,_⟩ := trace_slope_orbit_outside hT
    (trace_slope_coprime_outside hT hS hs hc.symm) j
  exact ⟨h₁,h₂,h₃⟩

theorem jetTorsionAvoidInt (hT : n • T = 0) (hS : m • S = 0) (hs : S ≠ 0)
    (hc : Nat.Coprime m n) (j : ℤ) :
    S + j • T ≠ 0 ∧ S + j • T ≠ T ∧ S + j • T ≠ -T := by
  have h : S + j • T ∉ AddSubgroup.zmultiples T := by
    intro hj
    have he := (AddSubgroup.zmultiples T).sub_mem hj
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨j,rfl⟩)
    rw [add_sub_cancel_right] at he
    exact trace_slope_coprime_outside hT hS hs hc.symm he
  have ht : T ∈ AddSubgroup.zmultiples T :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul T⟩
  exact ⟨fun e => h (e.symm ▸ (AddSubgroup.zmultiples T).zero_mem),
    fun e => h (by rw [e]; exact ht),
    fun e => h (by rw [e]; exact (AddSubgroup.zmultiples T).neg_mem ht)⟩

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F} {P Q : W.Point}

theorem jetTorsionAvoidX (hQ : n • Q = 0) (hP : m • P = 0)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hc : Nat.Coprime m n) (j : ℕ) :
    affineCoords W (P + j • Q) false ≠ affineCoords W Q false := by
  obtain ⟨hz,he,hn⟩ := jetTorsionAvoid hQ hP hp hc j
  exact Ne.symm (trace_slope_coordinate W Q _ hq hz he hn)

theorem jetTorsionAvoidXInt (hQ : n • Q = 0) (hP : m • P = 0)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hc : Nat.Coprime m n) (j : ℤ) :
    affineCoords W (P + j • Q) false ≠ affineCoords W Q false := by
  obtain ⟨hz,he,hn⟩ := jetTorsionAvoidInt hQ hP hp hc j
  exact Ne.symm (trace_slope_coordinate W Q _ hq hz he hn)

end Q484.CrystalFull

