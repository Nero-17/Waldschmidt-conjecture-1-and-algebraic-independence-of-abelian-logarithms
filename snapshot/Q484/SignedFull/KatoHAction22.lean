import Q484.SignedFull.KatoHTrace22

namespace Q484.Signed
variable {G Δ M : Type*} [Group G] [Group Δ] [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ)

theorem katoConjMul22 (u v : G) (f : π.ker → M) :
    katoConjCochain22 π (u * v) f =
      katoConjCochain22 π u (katoConjCochain22 π v f) := by
  funext n
  change (u * v) • f (katoConjArg22 π (u * v) n) =
    u • v • f (katoConjArg22 π v (katoConjArg22 π u n))
  rw [mul_smul]
  have e : katoConjArg22 π (u * v) n = katoConjArg22 π v (katoConjArg22 π u n) := by
    apply Subtype.ext
    simp only [katoConjArg22, mul_inv_rev, mul_assoc]
  rw [e]

theorem katoInner22 (u : π.ker) (f : π.ker → M)
    (hf : ∀ a b : π.ker, f (a * b) = f a + a • f b) :
    katoConjCochain22 π (u : G) f - f = signedCoboundary π.ker M (f u) := by
  funext n
  have e : u * katoConjArg22 π u n = n * u := by
    apply Subtype.ext
    simp only [katoConjArg22, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  have h := congrArg f e
  rw [hf, hf n] at h
  change u • f (katoConjArg22 π u n) - f n = n • f u - f u
  have hh : u • f (katoConjArg22 π u n) = f n + n • f u - f u :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  rw [hh]
  abel

theorem katoHAction22 [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    (s : Δ → G) (hs : ∀ x, π (s x) = x)
    (act : Δ → katoHOne22 π.ker M →+ katoHOne22 π.ker M)
    (rep : ∀ x (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
        (act x b).val = QuotientAddGroup.mk (katoConjCochain22 π (s x) f)) :
    (∀ b, act 1 b = b) ∧ ∀ x y b, act (x * y) b = act x (act y b) := by
  let q := QuotientAddGroup.mk' (signedCoboundary π.ker M).range
  have inner (u : π.ker) (f : π.ker → M) (hf : f ∈ signedCocycles π.ker M) :
      q (katoConjCochain22 π u f) = q f := by
    rw [← sub_eq_zero, ← map_sub, katoInner22 π u f hf.2]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
  constructor
  · intro b
    obtain ⟨f, hf, he⟩ := b.property
    apply Subtype.ext
    rw [rep 1 b f he.symm]
    exact (inner ⟨s 1, hs 1⟩ f hf).trans he
  · intro x y b
    obtain ⟨f, hf, he⟩ := b.property
    let u : π.ker := ⟨(s (x * y))⁻¹ * (s x * s y), by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hs, hs, hs, inv_mul_cancel]⟩
    have hu : s (x * y) * (u : G) = s x * s y := mul_inv_cancel_left _ _
    apply Subtype.ext
    rw [rep x _ _ (rep y b f he.symm), ← katoConjMul22, ← hu, katoConjMul22]
    exact rep (x * y) b _ (he.symm.trans (inner u f hf).symm)

#print axioms katoHAction22
end Q484.Signed
