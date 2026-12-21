import Q484.Crystal.ExceptionNeroRealizationSource
import Q484.MixedSlots.ThreeShiftInverse

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J : Type} {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

private theorem sourceInt {l : ℕ} [Fact l.Prime] (a : ℤ) :
    reduces (a : ℚ) (a : ZMod l) := ⟨a,1,by simp,by simp,by simp⟩

private theorem sourceEvalInt (u : I × Fin 5 → ℤ) (p : MvPolynomial (I × Fin 5) ℤ) :
    (eval u p : ℚ) = eval₂Hom (RingHom.id ℚ) (fun i => (u i : ℚ))
      (MvPolynomial.map (Int.castRingHom ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Int.cast_add,hp,hq]
  | mul_X p i hp => simp [hp]

private theorem sourcePhysicalReduces {l : ℕ} [Fact l.Prime]
    (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (S : I × Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod l))
    (rel : ∀ a i j, reduces (R a i j) (S a i j)) (i j : Fin d) :
    reduces (physical w first R e i j) (physical w first S e i j) := by
  have h0 : reduces 0 (0 : ZMod l) := by simpa using sourceInt (l := l) 0
  have h1 : reduces 1 (1 : ZMod l) := by simpa using sourceInt (l := l) 1
  simp only [physical,Matrix.of_apply]
  rcases e.symm i with u | ⟨a,r⟩ <;> rcases e.symm j with v | ⟨b,s⟩
  · exact h1
  · exact h0
  · exact h0
  · by_cases he : a = b
    · simpa only [block,if_pos he] using rel (original w first b) r s
    · simpa only [block,if_neg he] using h0

theorem sourceClear [Fintype I] (den : ℕ)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (u : I × Fin 5 → ℤ),
      (D.map (eval u)).map (Int.castRingHom (ZMod l)) =
        (den : ZMod l) • physical w first (fun a =>
          (B a).map (fun q => (q.num : ZMod l) / q.den) *
          fiveShears (fun t => (u (a.1,t) : ZMod l)) *
          ((B a)⁻¹).map (fun q => (q.num : ZMod l) / q.den)) e := by
  have large (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) :
      ∀ᶠ l : ℕ in atTop, ∀ a i j, (A a i j).den < l :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [large B,large (fun a => (B a)⁻¹)] with l hb hi
  intro inst u
  have hs (a : I) (r s : Fin 2) :
      reduces (fiveShears (fun t => (u (a,t) : ℚ)) r s)
        (fiveShears (fun t => (u (a,t) : ZMod l)) r s) := by
    have hh (F : Type) [Field F] :
        (neroSquareShears (fun t => u (a,t))).map (Int.castRingHom F) =
          fiveShears (fun t => (u (a,t) : F)) :=
      exceptionNeroSquareShears (fun t => u (a,t)) (Int.castRingHom F)
    rw [← hh ℚ, ← hh (ZMod l)]
    exact sourceInt (neroSquareShears (fun t => u (a,t)) r s)
  ext i j : 1
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  apply reducesUnique (sourceInt _)
  rw [sourceEvalInt, h, map_nsmul, nsmul_eq_mul]
  apply reducesMul (by simpa using sourceInt (l := l) (den : ℤ))
  change reduces (((sourceT w first e B).map
    (eval₂Hom (RingHom.id ℚ) (fun i => (u i : ℚ)))) i j) _
  rw [sourceT_eval]
  apply sourcePhysicalReduces
  intro a r s
  simp only [Matrix.mul_apply, Matrix.map_apply, RingHom.id_apply]
  exact reducesSum _ fun t => reducesMul (reducesSum _ fun j =>
    reducesMul (reducesRat _ (hb a r j)) (hs a.1 j t)) (reducesRat _ (hi a t s))

end Q484.Crystal.NeroFirstCopy
