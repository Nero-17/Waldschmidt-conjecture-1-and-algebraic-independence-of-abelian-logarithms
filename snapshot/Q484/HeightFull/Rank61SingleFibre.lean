import Q484.JointCrystal.ManyNodeFrameDoublePhysical
import Q484.HeightFull.SameCurveAugment

namespace Q484.HeightFull
open Q484.JointCrystal Q484.Height Finset
open scoped Classical

def rank61SplitCols {I J R : Type} :
    ((SingleCol I J → R) × (Fin 2 × Fin 2 → R)) ≃ (Q484.Crystal.Col I J → R) where
  toFun p c := match c with
    | .fixed a b => p.2 (a,b)
    | c => p.1 (collapseCol c)
  invFun y := ((fun c => match c with
    | .inr (.inr (a,b)) => y (.moving a b)
    | c => y (selectCol c)), fun t => y (.fixed t.1 t.2))
  left_inv p := by
    apply Prod.ext
    · funext c
      rcases c with (⟨⟩ | ((⟨i,a⟩ | j) | ⟨a,b⟩)) <;> rfl
    · funext t
      rfl
  right_inv y := by
    funext c
    cases c <;> rfl

theorem rank61SingleFibre {X T Y : Type} [Fintype X] [Fintype T] [Nonempty T] [Fintype Y]
    (split : X × T ≃ Y) (bad : Finset Y) (weight : ℕ)
    (bound : bad.card * weight ≤ Fintype.card Y)
    (good : X → Prop) (lift : ∀ x t, split (x,t) ∉ bad → good x) :
    (univ.filter fun x => ¬ good x).card * weight ≤ Fintype.card X := by
  classical
  let deleted := univ.filter fun x => ¬ good x
  have sub : (deleted ×ˢ (univ : Finset T)).map split.toEmbedding ⊆ bad := by
    intro y hy
    obtain ⟨⟨x,t⟩,h,rfl⟩ := mem_map.mp hy
    by_contra hn
    exact (mem_filter.mp (mem_product.mp h).1).2 (lift x t hn)
  have size := (Nat.mul_le_mul_right weight (card_le_card sub)).trans bound
  rw [card_map,card_product,card_univ,← Fintype.card_congr split,Fintype.card_prod,
    Nat.mul_right_comm deleted.card (Fintype.card T) weight] at size
  exact Nat.le_of_mul_le_mul_right size Fintype.card_pos

theorem rank61SingleGood {I E A Y J₀ : Type} [Fintype J₀] {J : I → Type}
    [LinearOrder I] [Fintype I] [AddCommGroup E] [AddCommGroup A] [Fintype Y]
    {N : ℕ} [NeZero N] (base : E → I → A) (mark : ∀ i, J i → A)
    (split : ((SingleCol I J₀ → ZMod N) × (Fin 2 × Fin 2 → ZMod N)) ≃ Y)
    (bad : Finset Y) (weight : ℕ) (bound : bad.card * weight ≤ Fintype.card Y)
    (r : (SingleCol I J₀ → ZMod N) → ZMod N)
    (z : (SingleCol I J₀ → ZMod N) → E)
    (a : (Fin 2 × Fin 2 → ZMod N) → Fin 2 → A)
    (b : (SingleCol I J₀ → ZMod N) → Fin 2 → A)
    (good : ∀ x t, split (x,t) ∉ bad → manyNodeDoubleGood base mark (r x) (z x) (a t) (b x)) :
    (univ.filter fun x => ¬ manyNodeDoubleGood base mark (r x) (z x) (b x) (b x)).card *
      weight ≤ Fintype.card (SingleCol I J₀ → ZMod N) := by
  refine rank61SingleFibre split bad weight bound _ ?_
  intro x t h
  obtain ⟨hg,_,hb⟩ := good x t h
  exact ⟨hg,hb,hb⟩

#print axioms rank61SingleFibre
#print axioms rank61SingleGood
end Q484.HeightFull
