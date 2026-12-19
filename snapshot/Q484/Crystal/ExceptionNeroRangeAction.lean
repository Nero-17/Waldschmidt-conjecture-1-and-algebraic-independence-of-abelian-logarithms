import Q484.Crystal.ExceptionNeroPreimageGround

namespace Q484.Crystal

variable {K U V γ : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

/-- Only readouts in the image have to represent translated functions.
Off the image the extension is zero. -/
noncomputable def exceptionNeroRangeAction (T : U →ₗ[K] V)
    (act : γ → U → U) (g : γ) (y : V) : V := by
  classical
  exact if h : ∃ x, T x = y then T (act g (Classical.choose h)) else 0

theorem exceptionNeroRangeActionOutside (T : U →ₗ[K] V)
    (act : γ → U → U) (g : γ) (y : V) (hy : y ∉ LinearMap.range T) :
    exceptionNeroRangeAction T act g y = 0 := by
  change ¬ ∃ x, T x = y at hy
  unfold exceptionNeroRangeAction
  rw [dif_neg hy]

theorem exceptionNeroRangeActionApply (T : U →ₗ[K] V) (act : γ → U → U)
    (sub : ∀ g x z, act g (x - z) = act g x - act g z)
    (kernel : ∀ g x, x ∈ LinearMap.ker T → act g x ∈ LinearMap.ker T)
    (g : γ) (x : U) : exceptionNeroRangeAction T act g (T x) = T (act g x) := by
  have h : ∃ z, T z = T x := ⟨x,rfl⟩
  unfold exceptionNeroRangeAction
  rw [dif_pos h]
  have hz : Classical.choose h - x ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker,map_sub,Classical.choose_spec h,sub_self]
  have eq := LinearMap.mem_ker.mp (kernel g _ hz)
  rw [sub,map_sub] at eq
  exact sub_eq_zero.mp eq

/-- Descend the source actions without selecting a linear section of the grid. -/
theorem exceptionNeroRangeActionGround {L D H : Type} [Field L] [Algebra L K]
    [AddCommGroup D] [Module L D] [AddCommGroup H] [Module L H]
    [Module L U] [Module L V] [IsScalarTower L K U]
    (ι : D →ₗ[L] U) (κ : H →ₗ[L] V)
    (source : exceptionNeroExpansions K ι) (target : exceptionNeroExpansions K κ)
    (extendRows : ∀ r : H →ₗ[L] L, ∃ ρ : V →ₗ[K] K,
      ∀ h, ρ (κ h) = algebraMap L K (r h))
    (T : U →ₗ[K] V) (t : D →ₗ[L] H) (ht : ∀ d, T (ι d) = κ (t d))
    (W : Submodule K U) (hw : exceptionNeroReadoutRows ι W)
    (B : Submodule K V) (lift : B ≤ LinearMap.range T) (pre : B.comap T ≤ W)
    (act : γ → U → U) (sub : ∀ g x z, act g (x - z) = act g x - act g z)
    (kernel : ∀ g x, x ∈ LinearMap.ker T → act g x ∈ LinearMap.ker T)
    (stable : ∀ g x, x ∈ W → act g x ∈ W)
    (generate : ∀ S : Submodule K V, exceptionNeroReadoutRows κ S → B ≤ S →
      (∀ g y, y ∈ S → exceptionNeroRangeAction T act g y ∈ S) →
      LinearMap.range T ≤ S) : W = ⊤ := by
  exact exceptionNeroPreimageGround ι κ source target extendRows T t ht W hw B lift pre
    (exceptionNeroRangeAction T act) act
    (fun g x => (exceptionNeroRangeActionApply T act sub kernel g x).symm) stable generate

#print axioms exceptionNeroRangeActionOutside
#print axioms exceptionNeroRangeActionApply
#print axioms exceptionNeroRangeActionGround
end Q484.Crystal
