import U13MarkedPowerReadout
import U13ShortPre042
import Mathlib.Data.Finset.Sort

namespace Q484.Height
open Filter Topology Q484.Signed Q484.Mixed PowerSeries NormedSpace
open scoped Classical
local instance u13ThresholdPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 10000

private theorem u13OrderedPre (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T)
    {I : Type*} [Fintype I] [LinearOrder I]
    (ζ : ℚ_[p.val] → ℚ_[p.val]) (P : I → bernardiFibre W p)
    (hP : ∀ i, P i ≠ 0) :
    let X := fun A => bernardiActualX W p.val A + (W.b₂ : ℚ_[p.val]) / 12
    let Y := fun A => 2 * bernardiActualY W p.val A +
      (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val A + (W.a₃ : ℚ_[p.val])
    let s := fun A => -2 * X A / Y A
    (∀ i, X (P i) ≠ 0) → (∀ i, Y (P i) ≠ 0) →
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    let q := fun i => log (P i)
    let χ := fun i => ζ (q i)
    let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i)]
    (∀ i, s (P i) ≠ 0 ∧ Y (P i) * s (P i) = -2 * X (P i) ∧
      l i 1 - χ i = -1 / s (P i) ∧ (l i 1 - χ i) * (2 * X (P i)) = Y (P i)) ∧
    ∃ V : ℚ_[p.val] → bernardiFibre W p, Tendsto V (𝓝 0) (𝓝 0) ∧
      (∀ᶠ a in 𝓝 0, log (V a) = a) ∧
      ∀ (n₀ : ℕ) (x : ℚ_[p.val]) (v : I → Fin 2 → ℚ_[p.val])
        (Z g : I → I → ℚ_[p.val]) (S : Matrix (Fin 2) (Fin 2) ℚ_[p.val])
        (r : ℝ), 0 < r → ∀ U ∈ 𝓝 (0 : bernardiFibre W p),
        ∃ M : ℕ, ∀ m ≥ M, let a := (p.val : ℚ_[p.val]) ^ m;
          (∀ i, let A := V (a * v i 0) + V (a * (-(n₀ * x * l i 0)));
                A ∈ U ∧ log A = a * v i 0 - n₀ * (a * x) * l i 0 ∧ ‖log A‖ < r) ∧
          ‖a * x‖ < r ∧
          (∀ i b, ‖a * v i b - n₀ * (a * x) * l i b‖ < r) ∧
          (∀ i j, i ≤ j → ‖a * Z i j - χ j * (a * v i 0) +
            l j 0 * (a * v i 1) - n₀ * (a * x) * g i j‖ < r) ∧
          (∀ i j, ‖a * S i j‖ < r) ∧
          (∀ i, ‖a * Z i i - χ i * (a * v i 0) + q i * (a * v i 1) -
            n₀ * (a * x) * g i i‖ < r) := by
  intro X Y s hX hY
  letI := rankProjectiveTopology W p
  intro log q χ l
  let e := Fintype.orderIsoFinOfCardEq I rfl
  obtain ⟨bounds,V,cv,inv,sample⟩ := u13_short_pre042 W p hW d ζ
    (fun i => P (e i)) (fun i => hP (e i)) (fun i => hX (e i)) (fun i => hY (e i))
  refine ⟨?_,V,cv,inv,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact bounds j
  intro n₀ x v Z g S r hr U hU
  obtain ⟨M,hM⟩ := sample n₀ x (fun i => v (e i))
    (fun i j => Z (e i) (e j)) (fun i j => g (e i) (e j)) S r hr U hU
  refine ⟨M,?_⟩
  intro m hm a
  obtain ⟨hA,hx,hv,hZ,hS,hdiag⟩ := hM m hm
  refine ⟨?_,hx,?_,?_,hS,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hA j
  · intro i b
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hv j b
  · intro i j
    obtain ⟨i',rfl⟩ := e.surjective i
    obtain ⟨j',rfl⟩ := e.surjective j
    exact fun hij => hZ i' j' (e.le_iff_le.mp hij)
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact hdiag j

/-- Q484Recovery040: use the original W,p,d,P,hi,g,hg and shrinking V in
U13Limit at the marked KΓ sampling call (1599–1617,1923). The marked
points, χ, l, b, logarithmic pairs and n₀ below are outputs of the same
readout. Instantiate x,v,Z,S,ρ and the final neighbourhood with the limit
argument's data. Replace this conditional call by the restored 040
declaration there and recheck the common witnesses and threshold. -/
theorem u13_actual_gamma_threshold (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] [LinearOrder I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    let l := bernardiActualLog W p.val d
    ∀ V ∈ 𝓝 (0 : bernardiFibre W p),
    ∃ (bad : Finset Nat.Primes) (H : AddSubgroup (bernardiFibre W p))
      (J : ∀ q : ↥bad, AddSubgroup (bernardiFibre W q.val)) (n : ℕ),
      (∀ q : Nat.Primes, q ∉ bad → (W.map (Int.castRingHom (ZMod q.val))).IsElliptic) ∧
      (H : Set (bernardiFibre W p)) ⊆ V ∧ IsOpen (H : Set (bernardiFibre W p)) ∧
      (H : Set (bernardiFibre W p)).Infinite ∧ Finite (bernardiFibre W p ⧸ H) ∧ H.FiniteIndex ∧
      (∃ (e : ℚ_[p.val] → bernardiFibre W p) (r : ℝ), 0 < r ∧
        (H : Set (bernardiFibre W p)) = e '' Metric.ball 0 r ∧
        l '' (H : Set (bernardiFibre W p)) = Metric.ball 0 r ∧
        (∀ x ∈ H, ∀ y ∈ H, l (x+y) = l x + l y) ∧
        (∀ x ∈ H, e (l x) = x) ∧ (∀ z ∈ Metric.ball 0 r, l (e z) = z)) ∧
      (∀ q : ↥bad, IsOpen (J q : Set (bernardiFibre W q.val)) ∧
        (J q : Set (bernardiFibre W q.val)).Infinite ∧
        Finite (bernardiFibre W q.val ⧸ J q) ∧ (J q).FiniteIndex ∧
        ∀ A, A ≠ 0 → bernardiActualPoint W q.val.val A ∈ J q → U13MarkPole W q.val A) ∧
      0 < n ∧
      (∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • (n • P i)) = 0 → a = 0) ∧
      let marked := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        A ≠ 0 ∧ bernardiActualPoint W p.val A ∈ H ∧
        ∀ q : ↥bad, bernardiActualPoint W q.val.val A ∈ J q ∧ U13MarkPole W q.val A
      let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
      let σ := bernardiSum F
      let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
      let D := fun A => (den A : ℚ_[p.val])
      let param := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
      let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
      let s := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
          (2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃)
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let t := fun A => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) -
        1 / (s A : ℚ_[p.val])
      let G := H.comap (bernardiActualPoint W p.val)
      let readout := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        let B := bernardiActualPoint W p.val A
        marked A ∧ q A ≠ 0 ∧
        bernardiActualX W p.val B + (W.b₂ : ℚ_[p.val]) / 12 ≠ 0 ∧
        2 * bernardiActualY W p.val B + (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val B +
          (W.a₃ : ℚ_[p.val]) ≠ 0 ∧ U13MarkedAt F (D A) (param A) (q A)
      ∃ (logH : G →+ ℚ_[p.val]) (points : I → G),
        (∀ x : G, logH x = q x.val) ∧
        (∀ i, (points i).val = n • P i) ∧
        (∀ i, readout (n • P i)) ∧
        (∀ i j,
               let A := n • P i
               let B := n • P j
               readout (A+B) ∧ q (A+B) = q A + q B ∧
               logH (points i + points j) = q (A+B) ∧
               let r := D (A+B) * σ (q A) * σ (q B) / (D A * D B * σ (q A + q B))
               r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1 ∧
               let E := NormedSpace.exp (-t A * q B)
               let Y := (s B : ℚ_[p.val]) * D (A+B) / (D A * D B)
               let Hsplit := (s B : ℚ_[p.val]) * σ (q A + q B) / (σ (q A) * σ (q B)) * E
               (bernardiY A : ℚ_[p.val]) ≠ 0 ∧ (bernardiY B : ℚ_[p.val]) ≠ 0 ∧
               2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃ ≠ 0 ∧
               2 * bernardiY B + (W.a₁ : ℚ)*bernardiX B + W.a₃ ≠ 0 ∧
               (s A : ℚ_[p.val]) ≠ 0 ∧ (s B : ℚ_[p.val]) ≠ 0 ∧
               q A + q B ≠ 0 ∧ σ (q A + q B) ≠ 0 ∧
               -t A * q B ∈ Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius ∧
               bernardiUpperLog g E = -t A * q B ∧
               D A * D B ≠ 0 ∧ σ (q A) * σ (q B) ≠ 0 ∧ D A * D B * σ (q A + q B) ≠ 0 ∧
               Y ≠ 0 ∧ Hsplit ≠ 0 ∧ E ≠ 0 ∧ ‖E‖ = 1 ∧ Y / Hsplit ≠ 0 ∧
               Y / Hsplit * E = r ∧ ‖Y / Hsplit‖ = 1 ∧
               bernardiUpperLog g (Y / Hsplit) = bernardiUpperLog g r + t A * q B) ∧
        let Q := fun i => q (n • P i)
        let T := fun i => t (n • P i)
        let r := fun i j => D (n • P i + n • P j) * σ (Q i) * σ (Q j) /
          (D (n • P i) * D (n • P j) * σ (Q i + Q j))
        let Y := fun i j => (s (n • P j) : ℚ_[p.val]) * D (n • P i + n • P j) /
          (D (n • P i) * D (n • P j))
        let Hsplit := fun i j => (s (n • P j) : ℚ_[p.val]) * σ (Q i + Q j) /
          (σ (Q i) * σ (Q j)) * NormedSpace.exp (-T i * Q j)
        let P' := fun i => bernardiActualPoint W p.val (n • P i)
        let ζ := cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        let χ := fun i => ζ (Q i)
        let X := fun i => bernardiActualX W p.val (P' i) + (W.b₂ : ℚ_[p.val]) / 12
        let Y' := fun i => 2 * bernardiActualY W p.val (P' i) +
          (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val (P' i) + (W.a₃ : ℚ_[p.val])
        let s' := fun i => -2 * X i / Y' i
        let vec : I → Fin 2 → ℚ_[p.val] := fun i => ![Q i, χ i - 1 / s' i]
        let γ := fun i j => bernardiUpperLog g (r i j) + T i * Q j
        (∀ i, P' i ≠ 0 ∧ X i ≠ 0 ∧ Y' i ≠ 0 ∧ s' i ≠ 0 ∧
          (s (n • P i) : ℚ_[p.val]) = s' i ∧ vec i = ![Q i,T i] ∧
          T i - χ i = -1 / s' i ∧ (T i - χ i) * (2 * X i) = Y' i) ∧
        ∃ E : ℚ_[p.val] → bernardiFibre W p, Tendsto E (𝓝 0) (𝓝 0) ∧
          (∀ᶠ a in 𝓝 0, l (E a) = a) ∧
          ∀ U ∈ 𝓝 (0 : ℚ_[p.val]),
            let B := Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius
            ∃ n₀ : ℕ, 0 < n₀ ∧
              (∀ m : ℕ, n₀ ∣ m → 0 < m →
                (∀ i, m • Q i ∈ U ∧ m • T i ∈ U ∧ m • Q i ∈ B ∧ m • T i ∈ B) ∧
                ∀ i j, m • γ i j ∈ U ∧ m • γ i j ∈ B ∧
                  NormedSpace.exp (m • γ i j) = (Y i j / Hsplit i j)^m) ∧
              ∀ (x : ℚ_[p.val]) (v : I → Fin 2 → ℚ_[p.val])
                (Z : I → I → ℚ_[p.val]) (S : Matrix (Fin 2) (Fin 2) ℚ_[p.val])
                (ρ : ℝ), 0 < ρ → ∀ Ω ∈ 𝓝 (0 : bernardiFibre W p),
                ∃ M : ℕ, ∀ m ≥ M, let a := (p.val : ℚ_[p.val]) ^ m;
                  (∀ i, let A := E (a * v i 0) + E (a * (-(n₀ * x * vec i 0)));
                    A ∈ Ω ∧ l A = a * v i 0 - n₀ * (a * x) * vec i 0 ∧ ‖l A‖ < ρ) ∧
                  ‖a * x‖ < ρ ∧
                  (∀ i b, ‖a * v i b - n₀ * (a * x) * vec i b‖ < ρ) ∧
                  (∀ i j, i ≤ j → ‖a * Z i j - χ j * (a * v i 0) +
                    vec j 0 * (a * v i 1) - n₀ * (a * x) * γ i j‖ < ρ) ∧
                  (∀ i j, ‖a * S i j‖ < ρ) ∧
                  (∀ i, ‖a * Z i i - χ i * (a * v i 0) + Q i * (a * v i 1) -
                    n₀ * (a * x) * γ i i‖ < ρ) := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,
      logH,points,hlog,hpoints,read,pairs,power⟩ := u13_marked_power_readout W p hW d P hi g hg V hV
  refine ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D param q s R₀ t G readout
  refine ⟨logH,points,hlog,hpoints,read,pairs,?_⟩
  intro Q T r Y Hsplit P' ζ χ X Y' s' vec γ
  have lzero : l 0 = 0 := by
    obtain ⟨_,_,_,_,_,add,_,_⟩ := ball
    have he := add 0 H.zero_mem 0 H.zero_mem
    change l (0 + 0) = l 0 + l 0 at he
    rw [zero_add] at he
    exact add_left_cancel (he.symm.trans (add_zero (l 0)).symm)
  have nz (i : I) : P' i ≠ 0 := by
    intro h
    have hq : l (P' i) ≠ 0 := (read i).2.1
    exact hq ((congrArg l h).trans lzero)
  have nx (i : I) : X i ≠ 0 := (read i).2.2.1
  have ny (i : I) : Y' i ≠ 0 := (read i).2.2.2.1
  have align (i : I) : (s (n • P i) : ℚ_[p.val]) = s' i := by
    obtain ⟨ex,ey⟩ := bernardiActualXY_map W p.val (n • P i)
    unfold s s' X Y' P'
    rw [ex,ey] <;> push_cast <;> ring
  obtain ⟨localData,E,cv,inv,sample⟩ := u13OrderedPre W p hW d ζ P' nz nx ny
  refine ⟨?_,E,cv,inv,?_⟩
  · intro i
    obtain ⟨hs,_,hb,hy⟩ := localData i
    have te : T i = χ i - 1 / s' i := by
      rw [← align i] <;> rfl
    refine ⟨nz i,nx i,ny i,hs,align i,?_,?_,?_⟩
    · rw [te] <;> rfl
    · rw [te]
      exact hb
    · rw [te]
      exact hy
  intro U hU B
  obtain ⟨n₀,hn₀,step⟩ := power U hU
  refine ⟨n₀,hn₀,step,?_⟩
  intro x v Z S ρ hρ Ω hΩ
  exact sample n₀ x v Z γ S ρ hρ Ω hΩ

#print axioms u13_actual_gamma_threshold
end Q484.Height
