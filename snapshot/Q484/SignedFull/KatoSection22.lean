import Q484.SignedFull.KatoHOne22
import Q484.SignedFull.KatoDouble22

namespace Q484.Signed

theorem katoSection22 {G Δ M : Type*} [Group G] [Group Δ] [Fintype Δ]
    [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (s t : Δ → G) (hs : ∀ x, π (s x) = x) (ht : ∀ x, π (t x) = x)
    (f : π.ker → M) (hf : ∀ a b : π.ker, f (a * b) = f a + (a : G) • f b) :
    katoTransfer22 π t ht f - katoTransfer22 π s hs f ∈ (signedCoboundary G M).range := by
  let u : Δ → π.ker := fun x => ⟨(s x)⁻¹ * t x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, ht, inv_mul_cancel]⟩
  refine ⟨∑ x : Δ, s x • f (u x), ?_⟩
  funext g
  have term (x : Δ) :
      t (π g * x) • f (katoShift22 π t ht g x) - s (π g * x) • f (katoShift22 π s hs g x) =
      g • (s x • f (u x)) - s (π g * x) • f (u (π g * x)) := by
    have he : u (π g * x) * katoShift22 π t ht g x = katoShift22 π s hs g x * u x := by
      apply Subtype.ext
      simp only [u, katoShift22, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
    have he' := congrArg f he
    rw [hf, hf] at he'
    have hit := congrArg (fun a : M => s (π g * x) • a) he'
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul] at hit
    have h₁ : s (π g * x) * (u (π g * x) : G) = t (π g * x) := by
      simp only [u, mul_inv_cancel_left]
    have h₂ : s (π g * x) * (katoShift22 π s hs g x : G) = g * s x := by
      simp only [katoShift22, mul_assoc, mul_inv_cancel_left]
    rw [h₁, h₂] at hit
    rw [← mul_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((add_comm _ _).trans (hit.trans (add_comm _ _)))
  have perm : (∑ x : Δ, s (π g * x) • f (u (π g * x))) = ∑ x : Δ, s x • f (u x) :=
    Fintype.sum_equiv (Equiv.mulLeft (π g)) _ _ (fun _ => rfl)
  change g • (∑ x : Δ, s x • f (u x)) - (∑ x : Δ, s x • f (u x)) =
    (∑ x : Δ, t (π g * x) • f (katoShift22 π t ht g x)) -
      ∑ x : Δ, s (π g * x) • f (katoShift22 π s hs g x)
  rw [← Finset.sum_sub_distrib]
  simp only [term, Finset.sum_sub_distrib, perm, Finset.smul_sum]

#print axioms katoSection22
end Q484.Signed
