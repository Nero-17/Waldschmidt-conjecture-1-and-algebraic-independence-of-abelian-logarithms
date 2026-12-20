import Q484.MixedSlots.ThreeShiftEmbedding
import Q484.MixedSlots.ThreeShiftInverse
namespace Q484.MixedSlots

open Q484.Crystal MvPolynomial Filter
variable (e : Fin 6 ≃ Fin 3 × Fin 2)

theorem threeShiftPrepared (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
    (hr : ∀ i, (R i).det ≠ 0)
    (den : ℕ) (L : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) =
      den • neroSquareT (fun a => threeShiftIn e a * R a)
        (fun a => (R a)⁻¹ * threeShiftOut e a) i j) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (u : Fin 5 → ℤ)
      (B : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod l)),
      let r := fun a => (R a).map (fun q => (q.num : ZMod l) / (q.den : ZMod l))
      (∀ a, B a * r a = r a * fiveShears (fun i => (u i : ZMod l))) →
      (L.map (eval u)).map (Int.castRingHom (ZMod l)) =
        (den : ZMod l) • (threeShiftColumn B).submatrix e e := by
  simp only [threeShiftIn_mul, threeShiftOut_mul e (fun a => (R a)⁻¹)] at h
  filter_upwards [threeShiftClear _ _ den L h, threeShiftInverse R hr] with l clear inv
  intro inst u B r act
  let s := fun a => ((R a)⁻¹).map (fun q => (q.num : ZMod l) / (q.den : ZMod l))
  rw [threeShiftConjugate e r s B _ (fun a => inv a) act]
  have mapE : (fun a => (threeShiftE e R a).map (fun q => (q.num : ZMod l) / (q.den : ZMod l))) =
      threeShiftE e r := by
    funext a
    ext i j
    by_cases ha : (e i).1 = a <;> simp [threeShiftE,ha,r]
  have mapP : (fun a => (threeShiftP e (fun a => (R a)⁻¹) a).map
      (fun q => (q.num : ZMod l) / (q.den : ZMod l))) = threeShiftP e s := by
    funext a
    ext i j
    by_cases ha : a = (e j).1 <;> simp [threeShiftP,ha,s]
  rw [← mapE, ← mapP]
  exact clear u

#print axioms threeShiftPrepared
end Q484.MixedSlots
