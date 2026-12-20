import Q484.HeightFull.RigidAnalyticFrame
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {Λ : ℤ × ℤ →+ ℂ}

theorem divisorRigid (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (N D U : ℂ → ℂ) (hd : Dense {z | D z ≠ 0})
    (smooth : Differentiable ℂ U) (ratio : ∀ z, N z = U z * D z)
    (per : ∀ z a, N (z + Λ a) * D z = N z * D (z + Λ a))
    (nz : ∀ z a, D z ≠ 0 → D (z + Λ a) ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (lead : HasDerivAt N c 0) (lead' : HasDerivAt D c 0) (zero : D 0 = 0) :
    ∀ z, N z = D z := by
  have axis : U 0 = 1 := by
    have e := ((smooth 0).hasDerivAt.mul lead')
    rw [show U * D = N by funext z; exact (ratio z).symm] at e
    apply mul_right_cancel₀ hc
    simpa [zero] using e.unique lead
  have shift (a : ℤ × ℤ) : (fun z => U (z + Λ a)) = U := by
    funext x
    have closed : IsClosed {z | U (z + Λ a) = U z} :=
      isClosed_eq (smooth.continuous.comp (continuous_id.add continuous_const)) smooth.continuous
    apply (closure_minimal _ closed) (hd x)
    intro z hz
    have he := per z a
    rw [ratio,ratio,mul_assoc,mul_assoc,mul_comm (D (z + Λ a))] at he
    exact mul_right_cancel₀ (mul_ne_zero hz (nz z a hz)) he
  intro z
  have h := rigid_multiplier_one fund (fun a _ => U a) (fun _ => smooth)
    (fun x _ a => congrFun (shift a) x) (fun _ => axis) z 0
  change U z = 1 at h
  rw [ratio,h,one_mul]

#print axioms divisorRigid
end Q484.Height.MarkedUnit


