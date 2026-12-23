import Mathlib.Analysis.InnerProductSpace.ProdL2

open scoped InnerProductSpace
namespace Q484.PackSeven

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (S : Submodule ℝ (WithLp 2 (U × H))) (K : Submodule ℝ H)

/-- Restrict the adjoint relation of S to first coordinates in K. -/
def n6AdjointRelation : Submodule ℝ (WithLp 2 (H × U)) where
  carrier := {w | w.fst ∈ K ∧ ∀ p ∈ S, ⟪w.fst, p.snd⟫_ℝ = ⟪w.snd, p.fst⟫_ℝ}
  zero_mem' := by
    refine ⟨K.zero_mem, ?_⟩
    intro p _
    simp only [WithLp.zero_fst, WithLp.zero_snd, inner_zero_left]
  add_mem' := by
    intro a b ha hb
    refine ⟨K.add_mem ha.1 hb.1, ?_⟩
    intro p hp
    rw [WithLp.add_fst, WithLp.add_snd, inner_add_left, inner_add_left,
      ha.2 p hp, hb.2 p hp]
  smul_mem' := by
    intro r a ha
    refine ⟨K.smul_mem r ha.1, ?_⟩
    intro p hp
    rw [WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_left,
      real_inner_smul_left, ha.2 p hp]

theorem n6AdjointRelation_closed (hK : IsClosed (K : Set H)) :
    IsClosed (n6AdjointRelation S K : Set (WithLp 2 (H × U))) := by
  let F := WithLp.fstL 2 ℝ H U
  let D := WithLp.sndL 2 ℝ H U
  have eq : (n6AdjointRelation S K : Set (WithLp 2 (H × U))) =
      F ⁻¹' (K : Set H) ∩ ⋂ p : S, {w | ⟪F w, p.val.snd⟫_ℝ = ⟪D w, p.val.fst⟫_ℝ} := by
    ext w
    rw [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun hw => ⟨hw.1, fun p => hw.2 p.val p.property⟩,
      fun hw => ⟨hw.1, fun p hp => hw.2 ⟨p,hp⟩⟩⟩
  rw [eq]
  exact (hK.preimage F.continuous).inter (isClosed_iInter fun p =>
    isClosed_eq (F.continuous.inner continuous_const) (D.continuous.inner continuous_const))

/-- The graph is complete with its induced real inner product. Both projections are
continuous, and their joint range is exactly the restricted adjoint relation. -/
theorem n6AdjointFormGraph [CompleteSpace U] [CompleteSpace H] (hK : IsClosed (K : Set H)) :
    let G := n6AdjointRelation S K
    IsClosed (G : Set (WithLp 2 (H × U))) ∧ CompleteSpace G ∧
    ∃ (j : G →L[ℝ] H) (D : G →L[ℝ] U),
      (∀ w : G, j w = w.val.fst ∧ D w = w.val.snd) ∧
      (∀ w : G, ‖w‖ ^ 2 = ‖j w‖ ^ 2 + ‖D w‖ ^ 2) ∧
      ∀ (y : H) (z : U), (∃ w : G, j w = y ∧ D w = z) ↔
        y ∈ K ∧ ∀ p ∈ S, ⟪y, p.snd⟫_ℝ = ⟪z, p.fst⟫_ℝ := by
  let G := n6AdjointRelation S K
  have hc := n6AdjointRelation_closed S K hK
  refine ⟨hc, completeSpace_coe_iff_isComplete.mpr hc.isComplete,
    (WithLp.fstL 2 ℝ H U).comp G.subtypeL, (WithLp.sndL 2 ℝ H U).comp G.subtypeL,
    fun _ => ⟨rfl,rfl⟩, fun w => WithLp.prod_norm_sq_eq_of_L2 w.val, ?_⟩
  intro y z
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact w.property
  · intro h
    exact ⟨⟨WithLp.toLp 2 (y,z),h⟩,rfl,rfl⟩

#print axioms n6AdjointFormGraph
end Q484.PackSeven
