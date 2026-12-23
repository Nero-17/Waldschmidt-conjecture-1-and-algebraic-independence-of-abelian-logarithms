import U13ActualMarkHom
import U13ActualPairExponentDisc
import Q484.JointCrystal.CurveBoxUnitLogProduct

namespace Q484.Height
open Filter Topology Q484.Signed Q484.Mixed PowerSeries NormedSpace
open scoped Classical
local instance u13SplitPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem u13SplitAlgebra {p : ℕ} [Fact p.Prime]
    (g : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (a b c x y z s t q : ℚ_[p])
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : s ≠ 0)
    (hr : ‖c * x * y / (a * b * z)‖ = 1)
    (disc : -t * q ∈ Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius)
    (ne : NormedSpace.exp (-t * q) ≠ 0)
    (inv : bernardiUpperLog g (NormedSpace.exp (-t * q)) = -t * q) :
    let E := NormedSpace.exp (-t * q)
    let r := c * x * y / (a * b * z)
    let Y := s * c / (a * b)
    let H := s * z / (x * y) * E
    a * b ≠ 0 ∧ x * y ≠ 0 ∧ a * b * z ≠ 0 ∧
    Y ≠ 0 ∧ H ≠ 0 ∧ E ≠ 0 ∧ ‖E‖ = 1 ∧ Y / H ≠ 0 ∧
    Y / H * E = r ∧ ‖Y / H‖ = 1 ∧
    bernardiUpperLog g (Y / H) = bernardiUpperLog g r + t * q := by
  intro E r Y H
  have e1 : ‖E‖ = 1 := Q484.JointCrystal.curveBoxExpNorm p
    (g := -t * q) (by simpa only [Metric.mem_eball,edist_zero_right] using disc)
  have hY : Y ≠ 0 := div_ne_zero (mul_ne_zero hs hc) (mul_ne_zero ha hb)
  have hH : H ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero hs hz) (mul_ne_zero hx hy)) ne
  have hE : E ≠ 0 := ne
  have eq : Y / H * E = r := by
    unfold Y H r
    field_simp <;> ring
  have nz := div_ne_zero hY hH
  refine ⟨mul_ne_zero ha hb,mul_ne_zero hx hy,mul_ne_zero (mul_ne_zero ha hb) hz,
    hY,hH,hE,e1,nz,eq,?_,?_⟩
  · have en := congrArg norm eq
    rw [norm_mul,e1,mul_one] at en
    exact en.trans hr
  · have lg := bernardiUpperLog_mul g (Y / H) E nz hE
    have le : bernardiUpperLog g E = -t * q := inv
    rw [eq,le] at lg
    rw [lg]
    ring

theorem u13_actual_split_log (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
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
        ∀ i j,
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
               bernardiUpperLog g (Y / Hsplit) = bernardiUpperLog g r + t A * q B := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨U,hU,disc⟩ := u13_actual_pair_exponent_disc W p hW d g hg
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,
      logH,points,hlog,hpoints,read,pairs⟩ :=
    u13_actual_mark_hom W p hW d P hi (V ∩ U) (inter_mem hV hU)
  refine ⟨bad,H,J,n,good,fun _ h => (sub h).1,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D param q s R₀ t G readout
  refine ⟨logH,points,hlog,hpoints,read,?_⟩
  intro i j A B
  have ra : readout A := read i
  have rb : readout B := read j
  obtain ⟨rc,add,hpair,nr,vr,ur⟩ := pairs i j
  have rs : readout (A+B) := rc
  have sum : q (A+B) = q A + q B := add
  have na : U13MarkedAt F (D A) (param A) (q A) := ra.2.2.2.2
  have nb : U13MarkedAt F (D B) (param B) (q B) := rb.2.2.2.2
  have nc : U13MarkedAt F (D (A+B)) (param (A+B)) (q (A+B)) := rs.2.2.2.2
  have nq : q A + q B ≠ 0 := sum.symm.trans_ne nc.nq
  have ns : σ (q A + q B) ≠ 0 := (congrArg σ sum.symm).trans_ne nc.ns
  obtain ⟨_,sa,_,sb,small,ne,inv⟩ := disc A B ra.1.1 rb.1.1
    (sub ra.1.2.1).2 (sub rb.1.2.1).2
  have ca : (s A : ℚ_[p.val]) ≠ 0 := Rat.cast_ne_zero.mpr sa
  have cb : (s B : ℚ_[p.val]) ≠ 0 := Rat.cast_ne_zero.mpr sb
  have ya : (bernardiY A : ℚ_[p.val]) ≠ 0 := (div_ne_zero_iff.mp na.nt).2
  have yb : (bernardiY B : ℚ_[p.val]) ≠ 0 := (div_ne_zero_iff.mp nb.nt).2
  refine ⟨rs,sum,hpair,nr,vr,ur,ya,yb,(div_ne_zero_iff.mp sa).2,
    (div_ne_zero_iff.mp sb).2,ca,cb,nq,ns,small,inv,?_⟩
  exact u13SplitAlgebra g (D A) (D B) (D (A+B)) (σ (q A)) (σ (q B))
    (σ (q A + q B)) (s B : ℚ_[p.val]) (t A) (q B)
    na.nd nb.nd nc.nd na.ns nb.ns ns cb ur small ne inv

#print axioms u13_actual_split_log
end Q484.Height
