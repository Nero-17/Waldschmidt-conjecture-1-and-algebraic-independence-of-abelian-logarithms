import Q484.SignedFull.KatoTransfer22

namespace Q484.Signed

variable {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (s : Δ → G) (hs : ∀ x, π (s x) = x)

theorem katoDegree22 (f : G → M) (hf : ∀ a b, f (a * b) = f a + a • f b) :
    katoTransfer22 π s hs (fun n => f n) - Fintype.card Δ • f =
      signedCoboundary G M (∑ x : Δ, f (s x)) := by
  funext g
  change (∑ x : Δ, s (π g * x) • f (katoShift22 π s hs g x)) -
    Fintype.card Δ • f g = g • (∑ x : Δ, f (s x)) - ∑ x : Δ, f (s x)
  have term (x : Δ) : s (π g * x) • f (katoShift22 π s hs g x) =
      f g + g • f (s x) - f (s (π g * x)) := by
    have eq : s (π g * x) * (katoShift22 π s hs g x : G) = g * s x := by
      simp only [katoShift22, mul_assoc, mul_inv_cancel_left]
    have h := congrArg f eq
    rw [hf, hf g] at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  have perm : (∑ x : Δ, f (s (π g * x))) = ∑ x : Δ, f (s x) :=
    Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ (fun _ => rfl)
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, perm, Finset.smul_sum]
  abel

theorem katoDegreeQuotient22 :
    ∃ cor : ((π.ker → M) ⧸ (signedCoboundary π.ker M).range) →+
        ((G → M) ⧸ (signedCoboundary G M).range),
      (∀ f, cor (QuotientAddGroup.mk f) = QuotientAddGroup.mk (katoTransfer22 π s hs f)) ∧
      ∀ f : G → M, (∀ a b, f (a * b) = f a + a • f b) →
        cor (QuotientAddGroup.mk (fun n : π.ker => f n)) =
          Fintype.card Δ • (QuotientAddGroup.mk f : (G → M) ⧸ (signedCoboundary G M).range) := by
  let t : (π.ker → M) →+ (G → M) :=
    { toFun := katoTransfer22 π s hs
      map_zero' := by ext g; simp [katoTransfer22]
      map_add' := by
        intro x y
        funext g
        simp [katoTransfer22, smul_add, Finset.sum_add_distrib] }
  have desc : (signedCoboundary π.ker M).range ≤ (signedCoboundary G M).range.comap t := by
    rintro _ ⟨m, rfl⟩
    refine ⟨∑ x : Δ, s x • m, ?_⟩
    funext g
    change g • (∑ x : Δ, s x • m) - (∑ x : Δ, s x • m) =
      ∑ x : Δ, s (π g * x) • ((katoShift22 π s hs g x : G) • m - m)
    have perm : (∑ x : Δ, s (π g * x) • m) = ∑ x : Δ, s x • m :=
      Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ (fun _ => rfl)
    have eq (x : Δ) : s (π g * x) • ((katoShift22 π s hs g x : G) • m) =
        g • (s x • m) := by
      rw [← mul_smul, ← mul_smul]
      simp only [katoShift22, mul_assoc, mul_inv_cancel_left]
    simp only [smul_sub, eq, Finset.sum_sub_distrib, perm, Finset.smul_sum]
  refine ⟨QuotientAddGroup.map _ _ t desc, fun _ => rfl, ?_⟩
  intro f hf
  let q := QuotientAddGroup.mk' (signedCoboundary G M).range
  change q (katoTransfer22 π s hs (fun n => f n)) = Fintype.card Δ • q f
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub, katoDegree22 π s hs f hf]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩

#print axioms katoDegree22
#print axioms katoDegreeQuotient22
end Q484.Signed
