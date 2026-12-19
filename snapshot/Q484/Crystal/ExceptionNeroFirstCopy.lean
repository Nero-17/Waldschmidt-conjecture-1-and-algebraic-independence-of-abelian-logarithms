import Mathlib

namespace Q484.Crystal.NeroFirstCopy

noncomputable section
open Classical

variable {I J S R : Type} (w : J → S → I × Fin 4) (first : S)

abbrev Label (I J : Type) := (I × Fin 4) ⊕ J
abbrev Coord (I J : Type) := Unit ⊕ (Label I J × Fin 2)

def original : Label I J → I × Fin 4 := Sum.elim id (fun j => w j first)

def copy (j : J) (s : S) : Label I J :=
  if s = first then Sum.inr j else Sum.inl (w j s)

@[simp] theorem pullback (j : J) (s : S) :
    original w first (copy w first j s) = w j s := by
  by_cases h : s = first <;> simp [copy, original, h]

def address (j : J) (b : S → Fin 2) : S → Coord I J :=
  fun s => Sum.inr (copy w first j s, b s)

theorem address_inj {j k : J} {b c : S → Fin 2}
    (h : address w first j b = address w first k c) : j = k ∧ b = c := by
  constructor
  · have ht := congrArg Prod.fst (Sum.inr.inj (congrFun h first))
    simpa [copy] using ht
  · funext s
    exact congrArg Prod.snd (Sum.inr.inj (congrFun h s))

def bit : Coord I J → Fin 2 := Sum.elim (fun _ => 0) Prod.snd

variable [Semiring R]

def insertWord (j : J) : ((S → Fin 2) → R) →ₗ[R] ((S → Coord I J) → R) where
  toFun x a := if address w first j (bit ∘ a) = a then x (bit ∘ a) else 0
  map_add' x y := by
    funext a
    by_cases h : address w first j (bit ∘ a) = a <;> simp [h]
  map_smul' r x := by
    funext a
    by_cases h : address w first j (bit ∘ a) = a <;> simp [h]

def projectWord (j : J) : ((S → Coord I J) → R) →ₗ[R] ((S → Fin 2) → R) where
  toFun x b := x (address w first j b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover (j : J) (x : (S → Fin 2) → R) :
    projectWord w first j (insertWord w first j x) = x := by
  funext b
  change (if address w first j b = address w first j b then x b else 0) = x b
  exact if_pos rfl

theorem orthogonal {j k : J} (h : j ≠ k) (x : (S → Fin 2) → R) :
    projectWord w first j (insertWord w first k x) = 0 := by
  funext b
  change (if address w first k b = address w first j b then x b else 0) = 0
  exact if_neg fun e => h (address_inj w first e).1.symm

variable [Fintype J]

def rightInput : (J → (S → Fin 2) → R) →ₗ[R] ((S → Coord I J) → R) :=
  ∑ j : J, (insertWord w first j).comp (LinearMap.proj j)

theorem read_rightInput (j : J) (x : J → (S → Fin 2) → R) :
    projectWord w first j (rightInput w first x) = x j := by
  simp only [rightInput, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum]
  rw [Finset.sum_eq_single j]
  · exact recover w first j (x j)
  · intro k _ h
    exact orthogonal w first (Ne.symm h) (x k)
  · simp

theorem rightInput_injective :
    Function.Injective (rightInput (R := R) w first) := by
  intro x y h
  funext j
  exact (read_rightInput w first j x).symm.trans
    ((congrArg (projectWord w first j) h).trans (read_rightInput w first j y))

end
end Q484.Crystal.NeroFirstCopy
