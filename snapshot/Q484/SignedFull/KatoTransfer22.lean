import Q484.Signed.KummerCocycles

namespace Q484.Signed

variable {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (s : Δ → G) (hs : ∀ x, π (s x) = x)

def katoShift22 (g : G) (x : Δ) : π.ker :=
  ⟨(s (π g * x))⁻¹ * g * s x, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, mul_assoc, inv_mul_cancel]⟩

noncomputable def katoTransfer22 (f : π.ker → M) (g : G) : M :=
  ∑ x : Δ, s (π g * x) • f (katoShift22 π s hs g x)

theorem katoTransferCocycle22 (f : π.ker → M)
    (hf : ∀ a b : π.ker, f (a * b) = f a + (a : G) • f b) (g h : G) :
    katoTransfer22 π s hs f (g * h) =
      katoTransfer22 π s hs f g + g • katoTransfer22 π s hs f h := by
  have shift (x : Δ) : katoShift22 π s hs (g * h) x =
      katoShift22 π s hs g (π h * x) * katoShift22 π s hs h x := by
    apply Subtype.ext
    simp only [katoShift22, Subgroup.coe_mul, map_mul, mul_assoc, mul_inv_cancel_left]
  have reindex :
      (∑ x : Δ, s (π g * (π h * x)) • f (katoShift22 π s hs g (π h * x))) =
      katoTransfer22 π s hs f g := by
    unfold katoTransfer22
    exact Fintype.sum_equiv (Equiv.mulLeft (π h)) _ _ (fun _ => rfl)
  rw [← reindex]
  unfold katoTransfer22
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [shift, hf, smul_add, map_mul, mul_assoc]
  congr 1
  rw [← mul_smul, ← mul_smul]
  simp only [katoShift22, mul_assoc, mul_inv_cancel_left]

theorem katoTransferTrace22 (f : π.ker → M) (n : π.ker) :
    katoTransfer22 π s hs f n =
      ∑ x : Δ, s x • f (⟨(s x)⁻¹ * (n : G) * s x, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
          show π n = 1 from n.property, mul_one, inv_mul_cancel]⟩ : π.ker) := by
  unfold katoTransfer22
  simp only [katoShift22, show π n = 1 from n.property, one_mul]

theorem katoTransferContinuous22 [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (hπ : Continuous π) (f : π.ker → M) (hf : Continuous f) :
    Continuous (katoTransfer22 π s hs f) := by
  unfold katoTransfer22
  apply continuous_finsetSum
  intro x _
  have hrep : Continuous (fun g : G => s (π g * x)) :=
    (continuous_of_discreteTopology (f := fun y : Δ => s (y * x))).comp hπ
  have hshift : Continuous (fun g : G => katoShift22 π s hs g x) :=
    ((hrep.inv.mul continuous_id).mul continuous_const).subtype_mk _
  exact hrep.smul (hf.comp hshift)

#print axioms katoTransferCocycle22
#print axioms katoTransferTrace22
#print axioms katoTransferContinuous22
end Q484.Signed
