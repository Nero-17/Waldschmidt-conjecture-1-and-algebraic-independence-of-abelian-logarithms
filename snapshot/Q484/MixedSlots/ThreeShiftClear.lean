import Q484.Crystal.ExceptionNeroSquareAct

namespace Q484.MixedSlots
open Q484.Crystal MvPolynomial Filter
set_option maxHeartbeats 2000000

variable {ℓ d : ℕ} [Fact ℓ.Prime]

def reduces (x : ℚ) (z : ZMod ℓ) : Prop :=
  ∃ a b : ℤ, (b : ZMod ℓ) ≠ 0 ∧ (b : ℚ) * x = a ∧ (b : ZMod ℓ) * z = a

private theorem reducesInt (a : ℤ) : reduces (a : ℚ) (a : ZMod ℓ) :=
  ⟨a, 1, by simp, by simp, by simp⟩

private theorem reducesAdd {x y : ℚ} {z w : ZMod ℓ}
    (hx : reduces x z) (hy : reduces y w) : reduces (x+y) (z+w) := by
  obtain ⟨a,b,hb,hx,hz⟩ := hx
  obtain ⟨c,e,he,hy,hw⟩ := hy
  refine ⟨a*e+b*c,b*e,by rw [Int.cast_mul]; exact mul_ne_zero hb he,?_,?_⟩
  · push_cast
    linear_combination (e : ℚ)*hx + (b : ℚ)*hy
  · push_cast
    linear_combination (e : ZMod ℓ)*hz + (b : ZMod ℓ)*hw

theorem reducesMul {x y : ℚ} {z w : ZMod ℓ}
    (hx : reduces x z) (hy : reduces y w) : reduces (x*y) (z*w) := by
  obtain ⟨a,b,hb,hx,hz⟩ := hx
  obtain ⟨c,e,he,hy,hw⟩ := hy
  refine ⟨a*c,b*e,by rw [Int.cast_mul]; exact mul_ne_zero hb he,?_,?_⟩
  · rw [Int.cast_mul, Int.cast_mul, ← hx, ← hy]
    ring
  · rw [Int.cast_mul, Int.cast_mul, ← hz, ← hw]
    ring

theorem reducesSum {ι : Type} (s : Finset ι) {x : ι → ℚ} {z : ι → ZMod ℓ}
    (h : ∀ i, reduces (x i) (z i)) : reduces (∑ i ∈ s, x i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (reducesInt (ℓ := ℓ) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact reducesAdd (h i) ih

theorem reducesRat (x : ℚ) (h : x.den < ℓ) :
    reduces x ((x.num : ZMod ℓ) / (x.den : ZMod ℓ)) := by
  have hn : (x.den : ZMod ℓ) ≠ 0 := fun he =>
    (Nat.not_le.mpr h) (Nat.le_of_dvd x.den_pos ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ _).mp he))
  refine ⟨x.num,x.den,by simpa using hn,?_,?_⟩
  · rw [Int.cast_natCast, Rat.den_mul_eq_num]
  · rw [Int.cast_natCast,mul_div_cancel₀ _ hn]

private theorem clearEval (u : Fin 5 → ℤ) (p : MvPolynomial (Fin 5) ℤ) :
    (eval u p : ℚ) = eval (fun i => (u i : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Int.cast_add,hp,hq]
  | mul_X p i hp => simp [hp]

theorem threeShiftClear (E : Fin 3 → Matrix (Fin d) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d) ℚ)
    (den : ℕ) (L : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 5) ℤ))
    (h : ∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • neroSquareT E P x y) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (u : Fin 5 → ℤ),
      (L.map (eval u)).map (Int.castRingHom (ZMod l)) =
        (den : ZMod l) • neroSquareBlock
          (fun a => (E a).map (fun q => (q.num : ZMod l) / q.den))
          (fun a => (P a).map (fun q => (q.num : ZMod l) / q.den))
          (fun _ => fiveShears (fun i => (u i : ZMod l))) := by
  have large {m n : ℕ} (A : Fin 3 → Matrix (Fin m) (Fin n) ℚ) :
      ∀ᶠ l : ℕ in atTop, ∀ a i j, (A a i j).den < l :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [large E,large P] with l he hp
  intro hl u
  let f := eval (fun i => (u i : ℚ))
  have ht : (neroSquareT E P).map f =
      neroSquareBlock E P (fun _ => fiveShears (fun i => (u i : ℚ))) := by
    rw [neroSquareT,exceptionNeroSquareBlockMap]
    have hc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (A.map C).map f = A := by
      ext i j
      simp [f]
    simp only [hc,exceptionNeroSquareShears]
    simp [f]
  have hs (i j : Fin 2) :
      reduces ((fiveShears (fun t => (u t : ℚ)) - 1) i j)
        ((fiveShears (fun t => (u t : ZMod l)) - 1) i j) := by
    have hh (F : Type) [Field F] :
        (neroSquareShears u).map (Int.castRingHom F) = fiveShears (fun t => (u t : F)) :=
      exceptionNeroSquareShears u (Int.castRingHom F)
    rw [← hh ℚ,← hh (ZMod l)]
    simpa [Matrix.sub_apply,Matrix.one_apply,apply_ite] using
      (reducesInt (ℓ := l) ((neroSquareShears u - 1) i j))
  ext i j : 1
  rw [Matrix.map_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  have rel : reduces (eval u (L i j) : ℚ)
      ((den : ZMod l) * neroSquareBlock
        (fun a => (E a).map (fun q => (q.num : ZMod l) / q.den))
        (fun a => (P a).map (fun q => (q.num : ZMod l) / q.den))
        (fun _ => fiveShears (fun t => (u t : ZMod l))) i j) := by
    rw [clearEval,h,map_nsmul,nsmul_eq_mul]
    change reduces ((den : ℚ) * ((neroSquareT E P).map f) i j) _
    rw [ht]
    apply reducesMul (by simpa using (reducesInt (ℓ := l) (den : ℤ)))
    simp only [neroSquareBlock,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.map_apply]
    apply reducesAdd
    · by_cases hij : i = j
      · simpa [Matrix.one_apply,hij] using (reducesInt (ℓ := l) 1)
      · simpa [Matrix.one_apply,hij] using (reducesInt (ℓ := l) 0)
    apply reducesSum
    intro a
    apply reducesSum
    intro r
    exact reducesMul (reducesSum _ fun t => reducesMul (reducesRat _ (he a i t)) (hs t r))
      (reducesRat _ (hp a r j))
  obtain ⟨a,b,hb,hq,hz⟩ := rel
  have hi : b * eval u (L i j) = a := by exact_mod_cast hq
  rw [← hi,Int.cast_mul] at hz
  exact mul_left_cancel₀ hb hz.symm

#print axioms threeShiftClear
end Q484.MixedSlots
