import Q484.Crystal.ExceptionNeroFillQuartic
import Q484.Crystal.ExceptionNeroQuadraticFill

namespace Q484.Crystal
noncomputable section
variable {K Z : Type} [Field K] [CharZero K]

def neroFillRead (p q : Fin 4 → K × K) (u : Z → Fin 2 → K)
    {k : ℕ} (c : Fin k → Fin 5 → K) (e : ℕ) (i : Fin 3) (z : Z) : K :=
  (∏ l, fourPolarRead p q (c l) (fun _ => u z)) *
    (if e = 0 then 1 else
      exceptionFourLinear (u z 0) (u z 1) (p (neroQuadraticIndex i)) *
      exceptionFourLinear (u z 0) (u z 1) (q (neroQuadraticIndex i)))

omit [CharZero K] in
private theorem neroFillSpanMul (f : Fin 3 → Z → K) (g h : Z → K)
    (hh : h ∈ Submodule.span K (Set.range f)) :
    g * h ∈ Submodule.span K (Set.range fun i => g * f i) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem exceptionNeroFillEven (w : K) (hw : w^2 = -3)
    (r s : Fin 4 → Fin 5 → K)
    (hr : ∀ (d : Fin 4) (v : Fin 2 → K),
      fourPolarRead (neroConcreteNormalize (neroConcreteP w))
        (neroConcreteNormalize (neroConcreteQ w)) (r d) (fun _ => v) =
      v 0 ^ d.val * v 1 ^ (3-d.val) * v 0)
    (hs : ∀ (d : Fin 4) (v : Fin 2 → K),
      fourPolarRead (neroConcreteNormalize (neroConcreteP w))
        (neroConcreteNormalize (neroConcreteQ w)) (s d) (fun _ => v) =
      v 0 ^ d.val * v 1 ^ (3-d.val) * v 1)
    (u : Z → Fin 2 → K) {a b : ℕ} (h : Even (a+b)) :
    ∃ c : Fin ((a+b)/4) → Fin 5 → K,
      (∀ l, c l ∈ Set.range r ∨ c l ∈ Set.range s) ∧
      (fun z => u z 0 ^ a * u z 1 ^ b) ∈ Submodule.span K
        (Set.range (neroFillRead (neroConcreteNormalize (neroConcreteP w))
          (neroConcreteNormalize (neroConcreteQ w)) u c ((a+b)%4))) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨c,x,y,hxy,hc,eq⟩ := exceptionNeroFillQuarticProduct _ _ r s hr hs
    (a := a) (b := b) (k := (a+b)/4) (e := (a+b)%4) (by omega)
  refine ⟨c,hc,?_⟩
  let p := neroConcreteNormalize (neroConcreteP w)
  let q := neroConcreteNormalize (neroConcreteQ w)
  let g : Z → K := fun z => ∏ l, fourPolarRead p q (c l) (fun _ => u z)
  have he : (fun z => u z 0 ^ a * u z 1 ^ b) =
      g * ((fun z => u z 0) ^ x * (fun z => u z 1) ^ y) := by
    funext z
    exact (eq (u z)).symm
  rw [he]
  by_cases hz : (a+b)%4 = 0
  · rw [show x = 0 by omega, show y = 0 by omega, pow_zero, pow_zero, mul_one, mul_one]
    apply Submodule.subset_span
    refine ⟨0,?_⟩
    funext z
    simp only [neroFillRead, hz, ite_true, mul_one] <;> rfl
  · have quad := exceptionNeroQuadraticFill w hw (fun z : Z => u z 0)
      (fun z : Z => u z 1) x y (by omega)
    have result := neroFillSpanMul _ g _ quad
    unfold neroFillRead
    simp only [hz, ite_false]
    exact result

#print axioms exceptionNeroFillEven
end
end Q484.Crystal
