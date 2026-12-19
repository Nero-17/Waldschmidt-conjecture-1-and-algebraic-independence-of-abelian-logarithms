import Q484.SignedFull.KatoHTrace22
import Q484.SignedFull.KatoSection22

namespace Q484.Signed
variable {G Δ B M : Type*} [Group G] [Group Δ] [Group B] [Fintype B]
    [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (ρ : G →* B) (t : B → π.ker) (ht : ∀ y, ρ (t y) = y)

theorem katoResStep23 (f : ρ.ker → M) (n : π.ker) :
    katoTransfer22 ρ (fun y => (t y : G)) ht f n =
      katoTransfer22 (ρ.comp π.ker.subtype) t ht
        (fun v => f ⟨v.val, v.property⟩) n := by
  unfold katoTransfer22
  rfl

theorem katoActionStep23 (u : ρ.ker) (f : (ρ.comp π.ker.subtype).ker → M)
    (hf : ∀ a b : (ρ.comp π.ker.subtype).ker, f (a*b) = f a + a.val • f b) :
    katoConjCochain22 π u (katoTransfer22 (ρ.comp π.ker.subtype) t ht f) -
      katoTransfer22 (ρ.comp π.ker.subtype) t ht
        (fun n => (u : G) • f ⟨katoConjArg22 π u n.val, by
          change ρ ((u : G)⁻¹ * (n.val : G) * u) = 1
          rw [map_mul, map_mul, map_inv, show ρ u = 1 from u.property,
            show ρ n.val = 1 from n.property, inv_one, one_mul, one_mul]⟩) ∈
        (signedCoboundary π.ker M).range := by
  let v := fun y => katoConjArg22 π u (t y)
  have same (n : π.ker) : ρ (katoConjArg22 π u n) = ρ n := by
    change ρ ((u : G)⁻¹ * (n : G) * u) = ρ n
    rw [map_mul, map_mul, map_inv, show ρ u = 1 from u.property, inv_one, one_mul, mul_one]
  have hv : ∀ y, ρ (v y) = y := fun y => (same (t y)).trans (ht y)
  obtain ⟨m,hm⟩ := katoSection22 (ρ.comp π.ker.subtype) v t hv ht f hf
  refine ⟨(u : G) • m, ?_⟩
  funext n
  have h := congrArg (fun z : M => (u : G) • z) (congrFun hm (katoConjArg22 π u n))
  have move (a : π.ker) (b : M) : (u : G) • (katoConjArg22 π u a • b) =
      a • ((u : G) • b) := by
    change (u : G) • (((u : G)⁻¹ * (a : G) * u) • b) = (a : G) • ((u : G) • b)
    rw [← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]
  change (u : G) • (katoConjArg22 π u n • m - m) =
    (u : G) • (_ - _) at h
  rw [smul_sub, move, smul_sub] at h
  refine h.trans ?_
  apply congrArg (fun z : M => (u : G) • katoTransfer22 (ρ.comp π.ker.subtype)
    t ht f (katoConjArg22 π u n) - z)
  unfold katoTransfer22
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  have e : (ρ.comp π.ker.subtype) (katoConjArg22 π u n) =
      (ρ.comp π.ker.subtype) n := same n
  simp only [katoShift22, e, v, move]
  congr 2
  apply congrArg f
  apply Subtype.ext
  apply Subtype.ext
  change ((u : G)⁻¹ * _ * u)⁻¹ * ((u : G)⁻¹ * _ * u) * ((u : G)⁻¹ * _ * u) =
    (u : G)⁻¹ * (_⁻¹ * _ * _) * u
  group

#print axioms katoResStep23
#print axioms katoActionStep23
end Q484.Signed
