import Q484.JointCrystal.JetCentral
import Q484.JointCrystal.KernelMany
import Q484.SignedFull.DirectHmodelsChart

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Matrix MvPolynomial
noncomputable section
variable {I J S V F R : Type}

def transportedJet [CommRing R] (B : S → Matrix (Fin 2) (Fin 2) R) (curve : I → S)
    (n : ℕ) (l : I → Fin 2 → R) (g : J → R) (row col : J → I) (χ q : I → R)
    (x : Col I J → R) (u : S) : Col I J → R
  | .scalar => x .scalar
  | .log i a => (B (curve i) *ᵥ (fun b => x (.log i b) - n * x .scalar * l i b)) a
  | .moving a b => (B u *ᵥ (fun j => x (.moving j b))) a
  | .fixed a b => x (.fixed a b)
  | .center t => x (.center t) - χ (col t) * x (.log (row t) 0) +
      q (col t) * x (.log (row t) 1) - n * x .scalar * g t

theorem transportedJet_single [Field F] (B : Matrix (Fin 2) (Fin 2) F) (curve : I → S)
    (n : ℕ) (l : I → Fin 2 → F) (g : J → F) (row col : J → I) (χ q : I → F)
    (x : Col I J → F) (u : S) :
    transportedJet (fun _ => B) curve n l g row col χ q x u =
      jetMap B (scaledMarks n l g) (centralCross row col χ q) x := by
  funext j
  cases j with
  | log i a => exact (jetMap_log _ _ _ _ _ _ _ _).symm
  | center t => exact (jetMap_center _ _ _ _ _ _ _ _ _ _).symm
  | _ => rfl

theorem transportedJet_letters [Field F] {Z Y : Type}
    (B : S → Matrix (Fin 2) (Fin 2) (MvPolynomial V F)) (curve : I → S) (n : ℕ)
    (l : I → Fin 2 → MvPolynomial V F) (g : J → MvPolynomial V F)
    (row col : J → I) (χ q : I → MvPolynomial V F)
    (x : Col I J → MvPolynomial V F) (u : S)
    (op : Z → Matrix Y Y (MvPolynomial (Col I J) F)) (node : V → F) :
    (fun z => ((op z).map (aeval (transportedJet B curve n l g row col χ q x u))).map (eval node)) =
    fun z => (op z).map (eval (transportedJet (fun s => (B s).map (eval node)) curve n
      (fun i j => eval node (l i j)) (eval node ∘ g) row col (eval node ∘ χ) (eval node ∘ q)
      (eval node ∘ x) u)) := by
  have he (j : Col I J) : eval node (transportedJet B curve n l g row col χ q x u j) =
      transportedJet (fun s => (B s).map (eval node)) curve n (fun i j => eval node (l i j))
        (eval node ∘ g) row col (eval node ∘ χ) (eval node ∘ q) (eval node ∘ x) u j := by
    cases j <;> simp [transportedJet,Matrix.mulVec,dotProduct]
  funext z
  ext i j : 1
  simp only [Matrix.map_apply]
  induction op z i j using MvPolynomial.induction_on with
  | C a => rw [aeval_C,eval_C]; change eval node (C a) = a; rw [eval_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => rw [map_mul,map_mul,hp,aeval_X,he,map_mul,eval_X]

#print axioms transportedJet_single
#print axioms transportedJet_letters
end
end Q484.Signed.Direct

