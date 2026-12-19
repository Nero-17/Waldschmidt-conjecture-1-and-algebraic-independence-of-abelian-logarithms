import Q484.TenBridge.D11CMGlue23
namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false

theorem d11CMcovered23 {K : Type*} [Field K] (P : Fin 3 → K) (nz : P ≠ 0)
    (eq : P 1 ^ 2 * P 2 = P 0 ^ 3 - P 0 * P 2 ^ 2) :
    ∃ b : Bool, P (if b then 1 else 2) ≠ 0 := by
  by_cases hz : P 2 = 0
  · refine ⟨true, ?_⟩
    change P 1 ≠ 0
    intro hy
    have hx : P 0 = 0 := by
      have h : P 0 ^ 3 = 0 := by simpa [hz] using eq.symm
      exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h
    apply nz
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · exact ⟨false, hz⟩

variable {T : Over (Spec (.of Ω))}
    (j : ∀ b : Bool, Over.mk (chartBase Ω (D11CMRing23 b)) ⟶ T)
    [∀ b, IsOpenImmersion (j b).left]
    (coords : ∀ x : T.left, ∃ (K : Type) (instK : Field K) (P : Fin 3 → K),
      P ≠ 0 ∧ P 1 ^ 2 * P 2 = P 0 ^ 3 - P 0 * P 2 ^ 2 ∧
      ∀ b : Bool, P (if b then 1 else 2) ≠ 0 → x ∈ Set.range (j b).left)

include coords in
theorem d11CMtwo23 : ∀ x : T.left, ∃ b : Bool, x ∈ Set.range (j b).left := by
  intro x
  obtain ⟨K,instK,P,nz,eq,h⟩ := coords x
  obtain ⟨b,hb⟩ := d11CMcovered23 P nz eq
  exact ⟨b,h b hb⟩

def d11CMcover23 (h : ∀ x : T.left, ∃ b : Bool, x ∈ Set.range (j b).left) :
    T.left.OpenCover.{0} where
  I₀ := Bool
  X b := Spec (.of (D11CMRing23 b))
  f b := (j b).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨h, inferInstance⟩

def d11CMcoverIso23 (h : ∀ x : T.left, ∃ b : Bool, x ∈ Set.range (j b).left)
    (b : Bool) : Over.mk ((d11CMcover23 j h).f b ≫ T.hom) ≅
      Over.mk (chartBase Ω (D11CMRing23 b)) := by
  change Over.mk ((j b).left ≫ T.hom) ≅ _
  rw [Over.w]
  exact Iso.refl _

#print axioms d11CMtwo23
#print axioms d11CMcoverIso23
end
end Q484.TenBridge
