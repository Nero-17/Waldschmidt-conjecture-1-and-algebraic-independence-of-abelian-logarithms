import U13MarkedPowerReadout
import Q484Recovery042

namespace Q484.Height
open Filter Topology Q484.Signed Q484.Mixed PowerSeries NormedSpace
open scoped Classical
local instance u13GammaCallPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

/- U13Short 条件支援。042 的精确接口由同版源码 4726b6b4f7 提取。
   回接处须代入原 W、p、hW、R、d，原有序标记 P、独立性 hi 和归一化对数 g、hg。
   V 是原读出的邻域，保留同一 bad、H、J、n、logH、points、readout 及公共幂。
   042 参数在文件末端由原声明消去，仍须与上游和实际下游共同复验。 -/
def U13Gamma042Interface : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {T : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) T)
    {I : Type} [Finite I] [LinearOrder I]
    (ζ : ℚ_[p.val] → ℚ_[p.val]) (P : I → bernardiFibre W p)
    (hP : ∀ i, P i ≠ 0),
    let X := fun A => bernardiActualX W p.val A + (W.b₂ : ℚ_[p.val]) / 12
    let Y := fun A => 2 * bernardiActualY W p.val A +
      (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val A + (W.a₃ : ℚ_[p.val])
    let s := fun A => -2 * X A / Y A
    (∀ i, X (P i) ≠ 0) → (∀ i, Y (P i) ≠ 0) →
    (∀ i, s (P i) ≠ 0 ∧ s (P i) * Y (P i) = -2 * X (P i) ∧
      1 / s (P i) = Y (P i) / (-2 * X (P i))) ∧
    letI := rankProjectiveTopology W p
    let log := bernardiActualLog W p.val d
    let q := fun i => log (P i)
    let χ := fun i => ζ (q i)
    let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i)]
    (∀ i, l i 1 - χ i = -1 / s (P i) ∧ (l i 1 - χ i) * s (P i) = -1) ∧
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
          (∀ i j, ‖a * S i j‖ < r)

def U13ShortMarkedGammaResult (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) : Prop :=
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
        (∀ [ord : LinearOrder I], let orig := P
         let short := s
         let P := fun i => bernardiActualPoint W p.val (n • orig i)
         let ζ := cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
         let X := fun A => bernardiActualX W p.val A + (W.b₂ : ℚ_[p.val]) / 12
         let Y := fun A => 2 * bernardiActualY W p.val A +
           (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val A + (W.a₃ : ℚ_[p.val])
         let s := fun A => -2 * X A / Y A
         (∀ i, s (P i) = (short (n • orig i) : ℚ_[p.val])) ∧
         (∀ i, s (P i) ≠ 0 ∧ s (P i) * Y (P i) = -2 * X (P i) ∧
           1 / s (P i) = Y (P i) / (-2 * X (P i))) ∧
         letI := rankProjectiveTopology W p
         let log := bernardiActualLog W p.val d
         let q := fun i => log (P i)
         let χ := fun i => ζ (q i)
         let l : I → Fin 2 → ℚ_[p.val] := fun i => ![q i, χ i - 1 / s (P i)]
         (∀ i, l i 1 - χ i = -1 / s (P i) ∧ (l i 1 - χ i) * s (P i) = -1) ∧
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
               (∀ i j, ‖a * S i j‖ < r)) ∧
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
        ∀ U ∈ 𝓝 (0 : ℚ_[p.val]),
          let B := Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius
          ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m → 0 < m →
            (∀ i, m • Q i ∈ U ∧ m • T i ∈ U ∧ m • Q i ∈ B ∧ m • T i ∈ B) ∧
            ∀ i j, m • (bernardiUpperLog g (r i j) + T i * Q j) ∈ U ∧
              m • (bernardiUpperLog g (r i j) + T i * Q j) ∈ B ∧
              NormedSpace.exp (m • (bernardiUpperLog g (r i j) + T i * Q j)) =
                (Y i j / Hsplit i j)^m

theorem u13ShortMarkedGammaConditional (gamma : U13Gamma042Interface)
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) :
    U13ShortMarkedGammaResult W p hW d P hi g hg := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  unfold U13Gamma042Interface at gamma
  unfold U13ShortMarkedGammaResult
  intro l V hV
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,
    logH,points,hlog,hpoints,read,pairs,powers⟩ :=
    u13_marked_power_readout W p hW d P hi g hg V hV
  refine ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D param q s R₀ t G readout
  refine ⟨logH,points,hlog,hpoints,read,?_,pairs,powers⟩
  intro ord orig short P' ζ X Y s'
  have hzero : l 0 = 0 := by
    have eq : q 0 = 0 := (hlog 0).symm.trans (map_zero logH)
    change l (bernardiActualPoint W p.val 0) = 0 at eq
    rwa [map_zero] at eq
  have hP' (i : I) : P' i ≠ 0 := by
    intro h
    have hq : l (P' i) ≠ 0 := (read i).2.1
    exact hq ((congrArg l h).trans hzero)
  have hX (i : I) : X (P' i) ≠ 0 := (read i).2.2.1
  have hY (i : I) : Y (P' i) ≠ 0 := (read i).2.2.2.1
  refine ⟨?_,gamma W p hW d ζ P' hP' hX hY⟩
  intro i
  let A := n • orig i
  change -2 * (bernardiActualX W p.val (bernardiActualPoint W p.val A) +
      (W.b₂ : ℚ_[p.val]) / 12) / (2 * bernardiActualY W p.val (bernardiActualPoint W p.val A) +
      (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val (bernardiActualPoint W p.val A) +
      (W.a₃ : ℚ_[p.val])) = (s A : ℚ_[p.val])
  rw [(bernardiActualXY_map W p.val A).1, (bernardiActualXY_map W p.val A).2]
  unfold s
  push_cast
  <;> rfl

theorem u13ShortMarkedGammaCall
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) :
    U13ShortMarkedGammaResult W p hW d P hi g hg := by
  apply u13ShortMarkedGammaConditional
  exact @recovery042_short_gamma

#print axioms u13ShortMarkedGammaConditional
#print axioms u13ShortMarkedGammaCall
end Q484.Height
