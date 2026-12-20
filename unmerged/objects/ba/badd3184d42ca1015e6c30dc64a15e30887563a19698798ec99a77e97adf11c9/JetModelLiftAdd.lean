import Q484.CrystalFull.JetModelChordAdd
import Q484.CrystalFull.JetModelPeriodBound
namespace Q484.CrystalFull
open Q484.Crystal Q484.Height

theorem jetModelLiftAdd {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {N : ℕ} (hn : 0 < N) (card : Nat.card {P : H // N • P = 0} = N^2)
    (bound : Finite (killedBy N G) ∧ Nat.card (killedBy N G) ≤ N^2)
    (r : G → H) (origin : r 0 = 0)
    (lift : ∀ t : H, N • t = 0 → ∃ p, N • p = 0 ∧ r p = t)
    (secant : ∀ p q, r p ≠ 0 → r q ≠ 0 → r q ≠ r p → r q ≠ -r p →
      r (p+q) = r p + r q) :
    Nat.card {P : G // N • P = 0} = N^2 ∧ JetLabelAdd N r := by
  classical
  letI := bound.1
  choose f hf using show ∀ t : H, ∃ p : G, N • t = 0 → N • p = 0 ∧ r p = t from by
    intro t
    by_cases h : N • t = 0
    · obtain ⟨p,hp⟩ := lift t h
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun e => (h e).elim⟩
  let u : killedBy N H → killedBy N G := fun t => ⟨f t.val,(hf _ t.property).1⟩
  have inj : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    exact (hf _ x.property).2.symm.trans ((congrArg r (congrArg Subtype.val e)).trans
      (hf _ y.property).2)
  have size : Nat.card (killedBy N G) = N^2 :=
    le_antisymm bound.2 (card ▸ Nat.card_le_card_of_injective u inj)
  have surj := ((Nat.bijective_iff_injective_and_card u).mpr ⟨inj,card.trans size.symm⟩).2
  have inv (p : G) (hp : N • p = 0) : N • r p = 0 ∧ f (r p) = p := by
    obtain ⟨x,e⟩ := surj ⟨p,hp⟩
    have eq : f x.val = p := congrArg Subtype.val e
    rw [← eq,(hf x.val x.property).2]
    exact ⟨x.property,rfl⟩
  have zero := (inv 0 (smul_zero N)).2
  rw [origin] at zero
  have add : JetLabelAdd N f := by
    apply jetModelChordAdd hn card f zero
    intro x y hx hy nx ny ne ng
    obtain ⟨px,ex⟩ := hf x hx
    obtain ⟨py,ey⟩ := hf y hy
    have eq := secant (f x) (f y) (by rwa [ex]) (by rwa [ey])
      (by rwa [ex,ey]) (by rwa [ex,ey])
    rw [ex,ey] at eq
    rw [← eq]
    exact (inv _ (by rw [nsmul_add,px,py,add_zero])).2
  refine ⟨size,?_⟩
  intro p q hp hq
  obtain ⟨a,b⟩ := inv p hp
  obtain ⟨c,d⟩ := inv q hq
  have eq := (hf _ (show N • (r p + r q) = 0 by rw [nsmul_add,a,c,add_zero])).2
  rwa [add _ _ a c,b,d] at eq
end Q484.CrystalFull
