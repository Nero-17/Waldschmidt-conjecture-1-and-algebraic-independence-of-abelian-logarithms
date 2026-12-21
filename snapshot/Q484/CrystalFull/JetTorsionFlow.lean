import Q484.CrystalFull.JetRate
import Q484.CrystalFull.JetTorsionError

namespace Q484.CrystalFull
variable {F K : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]

private theorem periodic_step {n : ℕ} (hn : 0 < n) (a : K) (f : ℕ → K)
    (period : f n = f 0) (step : ∀ j, j < n → f (j+1) = f j + a) : a = 0 := by
  have h (j : ℕ) (hj : j ≤ n) : f j = f 0 + (j:K)*a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step j hj,ih (by omega),Nat.cast_succ]
      ring
  have eq := h n le_rfl
  rw [period] at eq
  apply mul_left_cancel₀ (show (n:K) ≠ 0 by exact_mod_cast hn.ne')
  linear_combination -eq

theorem jetTorsionFlow (D : Derivation F K K) (A B α β : K)
    (smooth : A^3 - 27*B^2 ≠ 0)
    (dA : D A = -4*α*A - 6*β*B) (dB : D B = -6*α*B - β*A^2/3)
    (T : JetPoint K) (curve : T.y^2 = 4*T.x^3-A*T.x-B)
    (n : ℕ) (hn : 0 < n) (P : ℕ → JetPoint K)
    (hp : ∀ j, (P j).y^2 = 4*(P j).x^3-A*(P j).x-B)
    (period : P n = P 0)
    (chord : ∀ j, j < n → ∃ m, JetChord (P j) T (P (j+1)) m)
    (nz : ∀ j, j < n → (P (j+1)).y ≠ 0) :
    D T.x = β*T.y*T.b-2*β*T.x^2-2*α*T.x+A*β/3 ∧
    D T.y = β*(6*T.x^2-A/2)*T.b-(3*α+3*β*T.x)*T.y ∧
    D T.b = (β*T.x-α)*T.b-β*T.y/2 := by
  obtain ⟨u,⟨hx,hy,hb⟩,_⟩ := jetTorsionError D A B α β T.x T.y T.b curve smooth dA dB
  have ht : JetRate D A B α β T u.1 u.2 := ⟨curve,hx,hy,hb⟩
  have rate (j : ℕ) : ∃! z : K × K, JetRate D A B α β (P j) z.1 z.2 := by
    obtain ⟨z,⟨dx,dy,db⟩,unique⟩ := jetTorsionError D A B α β _ _ (P j).b (hp j) smooth dA dB
    exact ⟨z,⟨hp j,dx,dy,db⟩,fun w hw => unique w ⟨hw.dx,hw.dy,hw.db⟩⟩
  choose z hz using fun j => (rate j).exists
  have per : z n = z 0 := (rate 0).unique (by rw [← period]; exact hz n) (hz 0)
  have step (j : ℕ) (hj : j < n) :
      (z (j+1)).1 = (z j).1 + u.1 ∧ (z (j+1)).2 = (z j).2 + u.2 := by
    obtain ⟨m,hm⟩ := chord j hj
    exact jetRate_add (hz j) ht (hz (j+1)) hm (nz j hj)
  have h₁ := periodic_step hn u.1 (fun j => (z j).1) (congrArg Prod.fst per)
    (fun j hj => (step j hj).1)
  have h₂ := periodic_step hn u.2 (fun j => (z j).2) (congrArg Prod.snd per)
    (fun j hj => (step j hj).2)
  simpa only [h₁,h₂,mul_zero,add_zero] using And.intro hx (And.intro hy hb)

end Q484.CrystalFull
