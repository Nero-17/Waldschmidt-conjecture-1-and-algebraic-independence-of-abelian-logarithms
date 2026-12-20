import Q484.MixedFull.PhysicalJetCorrections
import Q484.AddChange.LetterSum
import Q484.QuantFull.GeometricLetters

namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division Q484.CompareFull Q484.Readout Q484.Smooth
open Q484.MovingCompare NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem finiteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

theorem sourceProjection {F I₁ T₂ : Type} [Fintype I₁] [Fintype T₂]
    [DecidableEq I₁] [DecidableEq T₂] [Field F] [NumberField F]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {d m N : ℕ} [NeZero N] (J : ℕ) (R u₀ : ℝ)
    (first : BoundedFrequency d m → FullGrid (I₁ ⊕ T₂) N → (Fin d → ℕ) → F)
    (y₁ : FullGrid (I₁ ⊕ T₂) N → T₂ → Fˣ)
    (chi : BoundedFrequency d m → T₂ → ℤ)
    (wt : BoundedFrequency d m → Fin d → ℤ) :
    let W := FullGrid (I₁ ⊕ T₂) N
    let rows := fun u y => Q484.Mixed.jetConvolution (first u y)
      (torusJet (y₁ y) (chi u) (fun i => (wt u i : F)))
    let Y₀ := JetIndex d J × W
    let Z₀ := fun u => productJet J (rows u)
    ∀ (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset W) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset W) (bad' : InfinitePlace F → Finset W)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ rows u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (rows u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (rows u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (hjoint : (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
      ≤ (m:ℝ)*R^(u₀-1)*Real.log 2)
    (hsize : (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c *
      ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^((m:ℝ)*R^(u₀-1)))
    (hZ : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c)
      ≤ (2:ℝ)^((m:ℝ)*R^u₀)),
    ∃ proj : Matrix Y₀ Y₀ F,
      ((1 - proj).rank : ℝ) * R^31 ≤ (Fintype.card Y₀ : ℝ) * (2 * (c:ℝ)) ∧
      (1-proj).rank * ⌊R⌋₊^31 ≤ (2*c) * Fintype.card Y₀ ∧
      jointEnvelope (K := F) (fun z => ∃ w i j, (Z₀ w * proj) i j = z)
        ((m:ℝ)*R^(u₀-1)*Real.log 2) ∧
      (∀ w (τ : F →+* ℂ) i j, ‖τ ((Z₀ w * proj) i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(u₀-1))) ∧
      (∀ v w i j, ‖algebraMap F (receiveField F q place v) ((Z₀ w * proj) i j)‖ ≤
        (2:ℝ)^((m:ℝ)*R^u₀)) := by
  intro W rows Y₀ Z₀ recvHeight fw sample hs p B c hp hr hp' bad bad' hf ha H hh hb hrow
  intro b aa reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax hjoint hsize hZ
  letI : Finite (BoundedFrequency d m) := finiteFreq d m
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  obtain ⟨proj,rank,joint,receive,arch⟩ := commonPhysicalJet (I:=FullGrid (I₁ ⊕ T₂) N) (J:=J) q place recvHeight fw
    sample hs p B c hp R hr hp' bad bad'
    (by intro l x; convert hf l x using 1; congr 2 <;> first | rfl | apply Subsingleton.elim)
    (by intro l x; convert ha l x using 1; congr 2 <;> first | rfl | apply Subsingleton.elim)
    H hh hb rows hrow b aa reg reg' A Hbudget hA hcst
    hb₀ haa hbudget hrate aMax hmax
  have rank' : ((1-proj).rank : ℝ) * R^31 ≤ (Fintype.card Y₀ : ℝ) * (2 * (c:ℝ)) := by
    convert rank using 1 <;> congr! <;> apply Subsingleton.elim
  refine ⟨proj,?_,?_,?_,?_,?_⟩
  · convert rank using 1 <;> congr! <;> apply Subsingleton.elim
  case refine_3 =>
    convert joint.mono (fun _ h => h) hjoint using 1 <;> congr! <;> apply Subsingleton.elim
  case refine_4 =>
    intro w τ i j
    convert (arch τ w i j).trans hsize using 1 <;> congr! <;> apply Subsingleton.elim
  case refine_5 =>
    intro v w i j
    convert (receive v w i j).trans hZ using 1 <;> congr! <;> apply Subsingleton.elim
  have h : ((1-proj).rank : ℝ) * (⌊R⌋₊:ℝ)^31 ≤ (2*(c:ℝ)) * Fintype.card Y₀ := by
    rw [mul_comm (2*(c:ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr) 31) (Nat.cast_nonneg _)) rank'
  convert (show (1-proj).rank * ⌊R⌋₊^31 ≤ (2*c) * Fintype.card Y₀ by exact_mod_cast h) using 1 <;> congr! <;> apply Subsingleton.elim

theorem sourceDeleted {R C : ℝ} {deleted rk n c a : ℕ} (hr : 0 < R)
    (hdel : (deleted:ℝ) * R^31 ≤ (n:ℝ) * a)
    (hrk : (rk:ℝ) * R^31 ≤ (n:ℝ) * (2*(c:ℝ)))
    (hc : (a:ℝ) + 2*c ≤ C * R) :
    ((deleted+rk:ℕ):ℝ) ≤ C*(R^30)⁻¹*n := by
  rw [Nat.cast_add, ← mul_le_mul_iff_left₀ (pow_pos hr 31)]
  calc
    _ = (deleted:ℝ)*R^31 + (rk:ℝ)*R^31 := add_mul _ _ _
    _ ≤ (n:ℝ)*a + (n:ℝ)*(2*c) := add_le_add hdel hrk
    _ ≤ (n:ℝ)*(C*R) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = _ := by field_simp; ring

end Q484.QuantTheta
