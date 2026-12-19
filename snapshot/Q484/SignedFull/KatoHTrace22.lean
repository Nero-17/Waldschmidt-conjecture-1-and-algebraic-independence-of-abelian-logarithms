import Q484.SignedFull.KatoHOne22

namespace Q484.Signed
variable {G Δ M : Type*} [Group G] [Group Δ] [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ)

def katoConjArg22 (u : G) (n : π.ker) : π.ker :=
  ⟨u⁻¹ * (n : G) * u, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, show π n = 1 from n.property,
      mul_one, inv_mul_cancel]⟩

def katoConjCochain22 (u : G) : (π.ker → M) →+ (π.ker → M) where
  toFun f n := u • f (katoConjArg22 π u n)
  map_zero' := by funext n; exact smul_zero u
  map_add' f g := by funext n; exact smul_add u _ _

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]

theorem katoConjDesc22 (u : G) :
    ∃ a : katoHOne22 π.ker M →+ katoHOne22 π.ker M,
      ∀ (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
        (a b).val = QuotientAddGroup.mk (katoConjCochain22 π u f) := by
  have move (n : π.ker) (m : M) :
      u • (katoConjArg22 π u n • m) = n • (u • m) := by
    change u • ((u⁻¹ * (n : G) * u) • m) = (n : G) • (u • m)
    rw [← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel_left]
  let t := QuotientAddGroup.map (signedCoboundary π.ker M).range
    (signedCoboundary π.ker M).range (katoConjCochain22 π u) (by
      rintro _ ⟨m, rfl⟩
      refine ⟨u • m, ?_⟩
      funext n
      change n • (u • m) - u • m = u • (katoConjArg22 π u n • m - m)
      rw [smul_sub, move])
  have keep (b : katoHOne22 π.ker M) : t b.val ∈ katoHOne22 π.ker M := by
    obtain ⟨f, hf, he⟩ := b.property
    rw [← he]
    refine ⟨katoConjCochain22 π u f, ⟨?_, ?_⟩, rfl⟩
    · have cont : Continuous (katoConjArg22 π u) :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
      exact continuous_const.smul (hf.1.comp cont)
    · intro n m
      have eq : katoConjArg22 π u (n * m) =
          katoConjArg22 π u n * katoConjArg22 π u m := by
        apply Subtype.ext
        simp only [katoConjArg22, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
      change u • f (katoConjArg22 π u (n * m)) =
        u • f (katoConjArg22 π u n) + n • (u • f (katoConjArg22 π u m))
      rw [eq, hf.2, smul_add, move]
  refine ⟨(t.comp (katoHOne22 π.ker M).subtype).codRestrict _ keep, ?_⟩
  intro b f he
  change t b.val = _
  rw [he]
  rfl

theorem katoHTrace22 [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (s : Δ → G) (hs : ∀ x, π (s x) = x) (hπ : Continuous π) :
    ∃ (res : katoHOne22 G M →+ katoHOne22 π.ker M)
      (cor : katoHOne22 π.ker M →+ katoHOne22 G M)
      (act : Δ → katoHOne22 π.ker M →+ katoHOne22 π.ker M),
      (∀ x (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
        (act x b).val = QuotientAddGroup.mk (katoConjCochain22 π (s x) f)) ∧
      (∀ b, res (cor b) = ∑ x : Δ, act x b) ∧
      ∀ a, cor (res a) = Fintype.card Δ • a := by
  obtain ⟨res, cor, hr, hc, deg⟩ := katoHOneDegree22 (M := M) π s hs hπ
  choose act ha using fun x => katoConjDesc22 (M := M) π (s x)
  refine ⟨res, cor, act, ha, ?_, deg⟩
  intro b
  obtain ⟨f, _, he⟩ := b.property
  apply Subtype.ext
  let q := QuotientAddGroup.mk' (signedCoboundary π.ker M).range
  change (res (cor b)).val = (katoHOne22 π.ker M).subtype (∑ x : Δ, act x b)
  rw [hr _ _ (hc b f he.symm), map_sum]
  have eq : (fun n : π.ker => katoTransfer22 π s hs f n) =
      ∑ x : Δ, katoConjCochain22 π (s x) f := by
    funext n
    rw [Finset.sum_apply]
    exact katoTransferTrace22 π s hs f n
  rw [eq]
  change q (∑ x : Δ, katoConjCochain22 π (s x) f) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x _ => (ha x b f he.symm).symm)

#print axioms katoHTrace22
end Q484.Signed
