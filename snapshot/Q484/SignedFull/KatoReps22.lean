import Q484.SignedFull.KatoDouble22

namespace Q484.Signed

variable {G Δ B M : Type*} [Group G] [Group Δ] [Group B]
    [Fintype Δ] [Fintype B] [AddCommGroup M] [DistribMulAction G M]
    (π : G →* Δ) (ρ : G →* B)

def katoSwap22 (u : (ρ.prod π).ker) : (π.prod ρ).ker :=
  ⟨u.val, by
    have h : (ρ u.val, π u.val) = ((1 : B), (1 : Δ)) := u.property
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

theorem katoReps22 (s : Δ → ρ.ker) (hs : ∀ x, π (s x) = x)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y)
    :
    ∃ (a b : Δ × B → G) (ha : ∀ x, (π.prod ρ) (a x) = x)
      (hb : ∀ x, (π.prod ρ) (b x) = x), ∀ f : (π.prod ρ).ker → M,
      katoTransfer22 π (fun x => (s x : G)) hs
        (katoTransfer22 (ρ.comp π.ker.subtype) t ht (fun u => f (katoNested22 π ρ u))) =
        katoTransfer22 (π.prod ρ) a ha f ∧
      katoTransfer22 ρ (fun y => (t y : G)) ht
        (katoTransfer22 (π.comp ρ.ker.subtype) s hs
          (fun u => f (katoSwap22 π ρ (katoNested22 ρ π u)))) =
        katoTransfer22 (π.prod ρ) b hb f := by
  have h₁ : ∀ x, ρ (s x) = 1 := fun x => (s x).property
  have h₂ : ∀ y, π (t y) = 1 := fun y => (t y).property
  have hb (x : Δ × B) : (π.prod ρ) ((t x.2 : G) * (s x.1 : G)) = x := by
    have h := katoProductSection22 ρ π (fun y => (t y : G)) ht h₂ s hs (x.2,x.1)
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  refine ⟨fun x => (s x.1 : G) * (t x.2 : G), fun x => (t x.2 : G) * (s x.1 : G),
    katoProductSection22 π ρ (fun x => (s x : G)) hs h₁ t ht, hb, fun f => ⟨?_, ?_⟩⟩
  · exact funext (katoDouble22 π ρ (fun x => (s x : G)) hs h₁ t ht f)
  · funext g
    refine (katoDouble22 ρ π (fun y => (t y : G)) ht h₂ s hs
      (fun u => f (katoSwap22 π ρ u)) g).trans ?_
    unfold katoTransfer22
    exact Fintype.sum_equiv (Equiv.prodComm B Δ) _ _ (fun _ => rfl)

#print axioms katoReps22
end Q484.Signed
