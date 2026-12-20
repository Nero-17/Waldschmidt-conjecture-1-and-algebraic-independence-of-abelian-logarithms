import Q484.Crystal.PDOverlapForms
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem entry75FormSum (x l : K) (f g : K →ₐ[k] K) (s : ℤ)
    (ω : KaehlerDifferential k K)
    (hω : pdPull g ω = pdPull f ω + (-s) • ω)
    (hl : D k K l = (f x - g x) • pdPull f ω + (x - g x) • ((-s) • ω))
    (a b : k) :
    let η := a • ω + b • (x • ω)
    ∃ c, pdPull g η - (pdPull f η - s • η) = D k K c := by
  intro η
  refine ⟨-(b • l), ?_⟩
  have hx : pdPull g (x • ω) =
      pdPull f (x • ω) - s • (x • ω) - D k K l := by
    rw [pdPull_smul, pdPull_smul, hω, hl, sub_smul, sub_smul, smul_add,
      neg_smul, smul_neg, smul_neg, smul_comm s x]
    abel
  have db : D k K (b • l) = b • D k K l := (D k K).toLinearMap.map_smul b l
  unfold η
  rw [map_add, map_add, map_smul (pdPull g) a, map_smul (pdPull g) b, map_smul (pdPull f) a, map_smul (pdPull f) b, hx, hω,
    neg_smul, map_neg, db, smul_add, smul_neg, smul_sub, smul_sub, smul_add,
    smul_comm s a, smul_comm s b]
  abel

#print axioms entry75FormSum
end Q484.JointCrystal





