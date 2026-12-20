import Q484.HeightComplex.RankJetMatch
import Q484.HeightFull.RankArchTorusJoint
import Q484.HeightFull.ChosenPhysicalHData
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.Height.MarkedProjection
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000

private theorem rankJetChord {x y a v u w : K} (hne : x ≠ a)
    (hx : (x-a)^2*(u+x+a)=(y-v)^2/4) (hy : (x-a)*(w+y)=(y-v)*(x-u)) :
    let l := (y-v)/(2*(x-a))
    u = l^2-x-a ∧ w = -y+2*l*(x-(l^2-x-a)) := by
  have h := sub_ne_zero.mpr hne
  have e : u = ((y-v)/(2*(x-a)))^2-x-a := by
    field_simp
    linear_combination 4 * hx
  refine ⟨e,?_⟩
  rw [← e]
  field_simp
  linear_combination hy

theorem rankJetManyActual (p : ℕ) [hp : Fact p.Prime]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : I ⊕ (Fin 2 ⊕ Fin 2) → F)
    (z : MarkParam I J → K) (c t : I → F) (row col : J → I)
    (S : I → PowerSeries F) (D : I → PowerSeries K) (y : I → Fin 3 → K) (ρ : J → F)
    (hs : ∀ i, PowerSeries.map σ (S i) = scalarSeries (D i))
    (hg : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3)
    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    (V : J → K)
    (hv : ∀ j, V j = hValue (initialH (D (row j)) (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))))
      (z (.inl (.inl (col j,0)))))
    (tor : ∀ j, σ (x (.inr (.inr (j,true)))) *
      NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))) * V j = σ (ρ j))
    (chord : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (row j))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (row j))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (row j)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (row j))))) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a))) :
    ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (row j)))) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (row j)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (row j)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l := by
  intro j a v q r
  obtain ⟨jet,ex,ey,eb⟩ := initial_spec (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j))))
  obtain ⟨hx,hy,hb⟩ := bounds (row j)
  rw [← ex] at hx
  rw [← ey] at hy
  rw [← eb] at hb
  have hu : y (row j) = ![initialX (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))) 0,
      initialY (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))) 0,
      initialB (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))) 0] := by
    rw [ex,ey,eb]
    funext i
    fin_cases i <;> rfl
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  refine ⟨_,_,_,jet,hu,fun m => (jet.bound (one_le_pow₀ hp1) hx hy hb (hg (.inl (row j))) m).1,hy,hb,?_⟩
  obtain ⟨he,hn,hu',hw,hb'⟩ := chord j
  obtain ⟨e₁,e₂⟩ := rankJetChord hn hu' hw
  refine ⟨by rw [ex]; exact hn,by rw [ex,ey]; exact he,?_,?_⟩
  · rw [rankJetMatch jet (hs (row j)) hu,← hv]
    exact tor j
  · rw [ex,ey,eb]
    exact ⟨e₁,e₂,hb'⟩

#print axioms rankJetManyActual

theorem rankJetActual (p : ℕ) [hp : Fact p.Prime]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c t : I → F) (row col : J → I)
    (S : PowerSeries F) (D : PowerSeries K) (y : I → Fin 3 → K) (ρ : J → F)
    (hs : PowerSeries.map σ S = scalarSeries D)
    (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    (V : J → K)
    (hv : ∀ j, V j = hValue (initialH D (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ g₂))
      (z (.inl (.inl (col j,0)))))
    (tor : ∀ j, σ (x (.inr (.inr (j,true)))) *
      NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))) * V j = σ (ρ j))
    (chord : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ g₂)) q 0
      let W := jetShift (initialY X Y B (σ g₂)) q 0
      Y^2 - 4*X^3 + 2*(σ g₂/2)*X = v^2 - 4*a^3 + 2*(σ g₂/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ g₂)) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a))) :
    ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ g₂) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ g₂/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ g₂/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l := by
  exact rankJetManyActual p x σ n (fun _ => g₂) z c t row col (fun _ => S) (fun _ => D)
    y ρ (fun _ => hs) (fun _ => hg) bounds V hv tor chord

#print axioms rankJetActual
end Q484.Signed.Direct
