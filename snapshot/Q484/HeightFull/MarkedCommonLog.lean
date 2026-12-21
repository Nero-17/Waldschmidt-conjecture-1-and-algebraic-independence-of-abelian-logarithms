import Q484.HeightComplex.MarkedGroundInfinite
import Q484.HeightFull.MarkedSectionAnalytic

namespace Q484.Height

theorem markedCommonLog {A B D : Type} {C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (j : A →+ B) (emb : A →+ C) (emb' : B →+ C)
    (proj : ℂ →+ C) (uni : ℂ →+ D) (realMap : B →+ D)
    (Λ : ℤ × ℤ →+ ℂ) (kernel : ∀ z, proj z = 0 → ∃ a, Λ a = z) (period : ∀ a, uni (Λ a) = 0)
    (logK : A → ℂ) (log : B → ℂ) (lawK : ∀ a, proj (logK a) = emb a)
    (law : ∀ b, proj (log b) = emb' b) (compat : ∀ a, emb' (j a) = emb a)
    (realLaw : ∀ b, uni (log b) = realMap b) (a : A) :
    uni (logK a) = realMap (j a) := by
  have hz : proj (logK a - log (j a)) = 0 := by rw [map_sub,lawK,law,compat,sub_self]
  obtain ⟨k,hk⟩ := kernel _ hz
  have he := period k
  rw [hk,map_sub,realLaw] at he
  exact sub_eq_zero.mp he

#print axioms markedCommonLog
end Q484.Height
