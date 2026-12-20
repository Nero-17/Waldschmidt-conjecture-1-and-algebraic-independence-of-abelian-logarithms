import Q484.Katz.Entry77TrimUnion
import Q484.SignedFull.DirectPsiRowField

namespace Q484.Katz
open Q484.Division Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical Q484.Signed.Direct
set_option maxHeartbeats 4000000

variable {F Base S : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] [Fintype S] {d J N : ℕ} [NeZero N]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {R cost recv arch : ℝ} {c : ℕ}

theorem entry77_group_costs (a : S → (Fin d → ZMod N) → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y j (_ : Unit) => a u y j) R c cost recv arch) :
    jetRowCosts (I := Multiplicative (Fin d → ZMod N)) q place J
      (fun u y j (_ : Unit) => a u y.toAdd j) R c cost recv arch :=
  Q484.Signed.Direct.psiRowField q place _ data

theorem entry77_group_union (hr : 0 < R)
    (a : S → (Fin d → ZMod N) → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y j (_ : Unit) => a u y j) R c cost recv arch)
    (small : ↥(primesOverFinset place (𝓞 F)) → S → Finset (Fin d → ZMod N))
    (budget : ∀ v u, ((small v u).card : ℝ) * R^62 + (Fintype.card (Fin d → ZMod N) : ℝ) * c ≤
      (Fintype.card (Fin d → ZMod N) : ℝ) * R^31) :
    ∃ (mask : ↥(primesOverFinset place (𝓞 F)) → S → Finset (Multiplicative (Fin d → ZMod N)))
      (deleted : ℕ),
      (∀ v u x, x ∈ small v u → Multiplicative.ofAdd x ∈ mask v u) ∧
      (∀ v u, Fintype.card (JetIndex d J) * (mask v u).card ≤ deleted) ∧
      (deleted : ℝ)*R^31 ≤ Fintype.card (JetIndex d J × Multiplicative (Fin d → ZMod N)) ∧
      ∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J →
        ‖algebraMap F (receiveField F q place v) (a u y.toAdd j)‖ ≤ (2:ℝ)^recv := by
  let smallG : ↥(primesOverFinset place (𝓞 F)) → S → Finset (Multiplicative (Fin d → ZMod N)) := fun v u => small v u
  have bg : ∀ v u, ((smallG v u).card : ℝ) * R^62 + (Fintype.card (Multiplicative (Fin d → ZMod N)) : ℝ) * c ≤
      (Fintype.card (Multiplicative (Fin d → ZMod N)) : ℝ) * R^31 := by
    intro v u
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (Fin d → ZMod N) ≃ (Fin d → ZMod N))]
    exact budget v u
  obtain ⟨mask,deleted,hsub,hcard,hdel,hraw⟩ :=
    Q484.HeightGrid.entry77_trim_union (I := Multiplicative (Fin d → ZMod N)) q place hr
      (fun u y => a u y.toAdd) (entry77_group_costs q place a data) smallG bg
  exact ⟨mask,deleted,fun v u _ hx => hsub v u hx,hcard,hdel,hraw⟩

#print axioms entry77_group_costs
#print axioms entry77_group_union
end Q484.Katz

