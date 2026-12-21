import Q484.SignedFull.KatoTransfer22

namespace Q484.Signed

variable {G Δ B M : Type*} [Group G] [Group Δ] [Group B]
    [Fintype Δ] [Fintype B] [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (ρ : G →* B)
    (s : Δ → G) (hs : ∀ x, π (s x) = x) (quiet : ∀ x, ρ (s x) = 1)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y)

include hs quiet ht in
theorem katoProductSection22 (x : Δ × B) :
    (π.prod ρ) (s x.1 * (t x.2 : G)) = x := by
  apply Prod.ext
  · change π (s x.1 * (t x.2 : G)) = x.1
    rw [map_mul, hs, show π (t x.2) = 1 from (t x.2).property, mul_one]
  · change ρ (s x.1 * (t x.2 : G)) = x.2
    rw [map_mul, quiet, ht, one_mul]

def katoNested22 (u : (ρ.comp π.ker.subtype).ker) : (π.prod ρ).ker :=
  ⟨(u.val : G), by
    rw [MonoidHom.mem_ker]
    exact Prod.ext u.val.property u.property⟩

/- For the tame and wild factors, the product transversal realizes
transitivity already on cochains. No change of representative is needed. -/
include hs quiet ht in
theorem katoDouble22 (f : (π.prod ρ).ker → M) (g : G) :
    katoTransfer22 π s hs
      (katoTransfer22 (ρ.comp π.ker.subtype) t ht (fun u => f (katoNested22 π ρ u))) g =
    katoTransfer22 (π.prod ρ) (fun x => s x.1 * (t x.2 : G))
      (katoProductSection22 π ρ s hs quiet t ht) f g := by
  unfold katoTransfer22
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  have hρ : (ρ.comp π.ker.subtype) (katoShift22 π s hs g x) = ρ g := by
    change ρ ((s (π g * x))⁻¹ * g * s x) = ρ g
    rw [map_mul, map_mul, map_inv, quiet, quiet, inv_one, one_mul, mul_one]
  have eq : katoNested22 π ρ
      (katoShift22 (ρ.comp π.ker.subtype) t ht (katoShift22 π s hs g x) y) =
      katoShift22 (π.prod ρ) (fun z => s z.1 * (t z.2 : G))
        (katoProductSection22 π ρ s hs quiet t ht) g (x,y) := by
    apply Subtype.ext
    change ((t ((ρ.comp π.ker.subtype) (katoShift22 π s hs g x) * y) : G)⁻¹ *
      ((s (π g * x))⁻¹ * g * s x) * (t y : G)) =
      (s (π g * x) * (t (ρ g * y) : G))⁻¹ * g * (s x * (t y : G))
    rw [hρ, mul_inv_rev]
    simp only [mul_assoc]
  have term (u : B) (v : (π.prod ρ).ker) :
      s (π g * x) • (t u : G) • f v = (s (π g * x) * (t u : G)) • f v :=
    (mul_smul _ _ _).symm
  exact (term _ _).trans
    (congrArg₂ (fun (u : B) (v : (π.prod ρ).ker) =>
      (s (π g * x) * (t u : G)) • f v)
      (congrArg (fun b : B => b * y) hρ) eq)

#print axioms katoDouble22
end Q484.Signed
