import Q484.Crystal.ExceptionNeroFillEven
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
noncomputable section
variable {K X : Type} [Field K]

def neroFreeFill (p q : Fin 4 → K × K) {k : ℕ} (c : Fin k → Fin 5 → K)
    (e : ℕ) (i : Fin 3) (v : Fin k → Fin 4 → Fin 2 → K)
    (a b : Fin 2 → K) (g : NeroSL K) : K :=
  (∏ l, fourPolarRead p q (c l) (fun j => g.val.mulVec (v l j))) *
    (if e = 0 then 1 else
      exceptionFourLinear (g.val.mulVec a 0) (g.val.mulVec a 1) (p (neroQuadraticIndex i)) *
      exceptionFourLinear (g.val.mulVec b 0) (g.val.mulVec b 1) (q (neroQuadraticIndex i)))

theorem exceptionNeroFreeFill [CharZero K] (w : K) (hw : w^2 = -3)
    (r s : Fin 4 → Fin 5 → K)
    (hr : ∀ (d : Fin 4) (v : Fin 2 → K),
      fourPolarRead (neroConcreteNormalize (neroConcreteP w))
        (neroConcreteNormalize (neroConcreteQ w)) (r d) (fun _ => v) =
      v 0 ^ d.val * v 1 ^ (3-d.val) * v 0)
    (hs : ∀ (d : Fin 4) (v : Fin 2 → K),
      fourPolarRead (neroConcreteNormalize (neroConcreteP w))
        (neroConcreteNormalize (neroConcreteQ w)) (s d) (fun _ => v) =
      v 0 ^ d.val * v 1 ^ (3-d.val) * v 1)
    (g : X → NeroSL K) (z : K) {a b : ℕ} (h : Even (a+b)) :
    ∃ c : Fin ((a+b)/4) → Fin 5 → K,
      (∀ l, c l ∈ Set.range r ∨ c l ∈ Set.range s) ∧
      (fun x => ((g x).val 0 0 + z * (g x).val 0 1)^a *
        ((g x).val 1 0 + z * (g x).val 1 1)^b) ∈ Submodule.span K
          (Set.range fun i : Fin 3 => fun x =>
            neroFreeFill (neroConcreteNormalize (neroConcreteP w))
              (neroConcreteNormalize (neroConcreteQ w)) c ((a+b)%4) i
              (fun _ _ => ![1,z]) ![1,z] ![1,z] (g x)) := by
  let u := fun x => (g x).val.mulVec ![1,z]
  obtain ⟨c,hc,span⟩ := exceptionNeroFillEven w hw r s hr hs u h
  refine ⟨c,hc,?_⟩
  have hu (x : X) (i : Fin 2) : u x i = (g x).val i 0 + z * (g x).val i 1 := by
    fin_cases i <;> simp [u, mul_comm]
  have eq : (fun x => ((g x).val 0 0 + z * (g x).val 0 1)^a *
        ((g x).val 1 0 + z * (g x).val 1 1)^b) =
      fun x => u x 0 ^ a * u x 1 ^ b := by
    funext x
    rw [hu,hu]
  rw [eq]
  exact span

#print axioms exceptionNeroFreeFill
end
end Q484.Crystal
