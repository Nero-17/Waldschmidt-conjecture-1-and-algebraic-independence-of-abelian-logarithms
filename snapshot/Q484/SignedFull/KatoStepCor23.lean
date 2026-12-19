import Q484.SignedFull.KatoStep23
namespace Q484.Signed

set_option maxHeartbeats 1800000 in
theorem katoStepCor23 {G D Δ B M : Type*} [Group G] [Group D] [Group Δ] [Group B]
    [Fintype B] [Fintype Δ] [AddCommGroup M] [DistribMulAction G M] [DistribMulAction D M]
    [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (π : G →* Δ) (ρ : G →* B) (π' : D →* Δ)
    (e : ρ.ker ≃* D) (he : ∀ x : ρ.ker, π' (e x) = π x)
    (act : ∀ x (m : M), e x • m = (x : G) • m)
    (s : Δ → ρ.ker) (hs : ∀ x, π (s x) = x)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y)
    (c : katoHOne22 π.ker M →+ katoHOne22 G M)
    (C : katoHOne22 π'.ker M →+ katoHOne22 D M)
    (d : katoHOne22 D M →+ katoHOne22 G M)
    (u : katoHOne22 π'.ker M →+ katoHOne22 π.ker M)
    (hc : ∀ a (f : π.ker → M), a.val = QuotientAddGroup.mk f →
      (c a).val = QuotientAddGroup.mk (katoTransfer22 π (fun x => (s x : G)) hs f))
    (hC : ∀ a (f : π'.ker → M), a.val = QuotientAddGroup.mk f →
      (C a).val = QuotientAddGroup.mk
        (katoTransfer22 π' (fun x => e (s x)) (fun x => (he _).trans (hs x)) f))
    (hd : ∀ a (f : D → M), a.val = QuotientAddGroup.mk f →
        (d a).val = QuotientAddGroup.mk
          (katoTransfer22 ρ (fun y => (t y : G)) ht (fun x => f (e x))))
    (hu : ∀ a (f : π'.ker → M), a.val = QuotientAddGroup.mk f →
        (u a).val = QuotientAddGroup.mk (katoTransfer22 (ρ.comp π.ker.subtype) t ht
          (fun x => f (katoUpper23 π ρ π' e he x)))) :
    ∀ a, d (C a) = c (u a) := by
  intro a
  obtain ⟨f,hf,hf'⟩ := a.property
  let j : (π.prod ρ).ker → ρ.ker := fun z => ⟨z.val, congrArg Prod.snd
    (show (π z.val,ρ z.val) = ((1 : Δ),(1 : B)) from z.property)⟩
  let k : (π.prod ρ).ker → π'.ker := fun z => ⟨e (j z), by
    rw [MonoidHom.mem_ker, he]
    exact congrArg Prod.fst (show (π z.val,ρ z.val) = ((1 : Δ),(1 : B)) from z.property)⟩
  have coc (x y : (π.prod ρ).ker) :
      f (k (x*y)) = f (k x) + (x : G) • f (k y) := by
    have h : k (x*y) = k x * k y := Subtype.ext (map_mul e (j x) (j y))
    rw [h, hf.2]
    exact congrArg (fun m => f (k x) + m) (act (j x) (f (k y)))
  have move : (fun x : ρ.ker => katoTransfer22 π' (fun z => e (s z))
      (fun z => (he _).trans (hs z)) f (e x)) =
      katoTransfer22 (π.comp ρ.ker.subtype) s hs
        (fun z => f (k (katoSwap22 π ρ (katoNested22 ρ π z)))) := by
    funext x
    unfold katoTransfer22
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [act]
    have shift : katoShift22 π' (fun z => e (s z)) (fun z => (he _).trans (hs z)) (e x) y =
        k (katoSwap22 π ρ (katoNested22 ρ π
          (katoShift22 (π.comp ρ.ker.subtype) s hs x y))) := by
      apply Subtype.ext
      change (e (s (π' (e x) * y)))⁻¹ * e x * e (s y) =
        e ((s (π x * y))⁻¹ * x * s y)
      rw [he, map_mul, map_mul, map_inv]
    rw [shift, he]
    rfl
  obtain ⟨a₁,a₂,h₁,h₂,h⟩ := katoReps22 (M := M) π ρ s hs t ht
  apply Subtype.ext
  rw [hd _ _ (hC a f hf'.symm), hc _ _ (hu a f hf'.symm), move]
  let q := QuotientAddGroup.mk' (signedCoboundary G M).range
  exact (congrArg q (h (fun z => f (k z))).2).trans
    ((QuotientAddGroup.eq_iff_sub_mem.mpr
      (katoSection22 (π.prod ρ) a₁ a₂ h₁ h₂ (fun z => f (k z)) coc)).trans
        (congrArg q (h (fun z => f (k z))).1).symm)

#print axioms katoStepCor23
end Q484.Signed
