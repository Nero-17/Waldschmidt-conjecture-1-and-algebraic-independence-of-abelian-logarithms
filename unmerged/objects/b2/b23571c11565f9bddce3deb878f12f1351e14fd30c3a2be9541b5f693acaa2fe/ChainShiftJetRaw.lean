import Q484.SingleCrystal.ChainShiftJetEntry
import Q484.SingleCrystal.ChainShiftJetBounds
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Mixed
open Q484.PositiveSection Q484.MovingCompare Q484.Smooth MvPolynomial Finset
open scoped Classical NumberField
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {I F U Y : Type} [Fintype I] [Field F] [NumberField F] {n : ℕ}
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
theorem chainShiftJetRaw [Fintype U] (W : Fin n → I → MvPolynomial I F) (q : U → MvPolynomial I F)
    (J d e : ℕ) (H G A B : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := F) (fun z => ∃ u m, (q u).coeff m = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ i j m, (W i j).coeff m = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hA : 0 ≤ A)
    (x : Y → I → F) {c : ℕ} {R H₀ : ℝ} (geo : ChainShiftJetGeometry c R A B H₀ x)
    (a : U → Y → (Fin n → ℕ) → F)
    (eq : ∀ u y k, (∑ i, k i) ≤ J →
      a u y k = 0 ∨ eval (x y) (mixedJetPoly W q u k) = a u y k) :
    letI := geo.fj
    letI := geo.dj
    letI := geo.ga
    letI := geo.fa
    letI := geo.da
    letI := geo.fp
    letI := geo.np
    letI := geo.dp
    let M := zeroWordHeight I n J d e H G
    let D := d+J*e
    let L := Real.log (((D : ℝ)+1)^Fintype.card I)
    let row := M + H₀*D + L
    let cap := (max 0 M + A*D + L) / Real.log 2
    let budget := (M + (B+A)*D + L) / Real.log 2
    ∀ m exponent bits : ℕ, 0 ≤ row →
    ballThreshold F + (⌈R^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
    cap ≤ m*R^(exponent+72) → (bits:ℝ) ≤ m*R^(exponent+72) → budget ≤ m*R^(exponent+72) →
    Nonempty (CurveShiftInput m exponent c R (fun u => productJet J (fun y : Multiplicative Y => a u y.toAdd))) := by
  letI := geo.fj
  letI := geo.dj
  letI := geo.ga
  letI := geo.fa
  letI := geo.da
  letI := geo.fp
  letI := geo.np
  letI := geo.dp
  intro M D L row cap budget m exponent bits hr hb hc hbits hbudget
  obtain ⟨rows,f,r,hf,hr',cost,maxr,fin,inf⟩ := chainShiftJetBounds W q J d e H G A B hd he hq hw hpA hwA hG hA x geo a eq
  have hl : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
  refine ⟨{
    J := geo.J, A := geo.A, P := geo.P, fw := geo.fw, hsz := geo.hsz,
    N := geo.N, g := geo.g, C := geo.C, hN := geo.hN, hg := geo.hg, hA := geo.hA,
    embed := geo.embed, loci := geo.loci, hbad := geo.hbad, recv := geo.recv,
    q := geo.q, hq := geo.hq, hc := geo.hc, hcg := geo.hcg, hi := geo.hi, hp := geo.hp, ht := geo.ht,
    accept := geo.accept, arch := geo.arch, good := geo.good, ha := geo.ha, hw := geo.hw,
    other := geo.other, B := bits, H := row, hh := hr, hb := by rw [geo.hsz]; exact hb,
    row := ?_, block := ?_, aa := r, aMax := cap, Hbudget := budget,
    haa := hr', hmax := maxr, harch := ?_, hfin := ?_,
    hpos := div_nonneg (add_nonneg (add_nonneg (le_max_left _ _) (mul_nonneg hA (Nat.cast_nonneg _))) hl)
      (Real.log_nonneg (by norm_num)), h₁ := hc, h₂ := hbits, h₃ := hbudget }⟩
  · intro y
    obtain ⟨b,l,hb',hl',vf,va,cc⟩ := rows y
    refine ⟨b,l,hb',hl',?_,?_,cc⟩
    · rintro v _ ⟨u,i,j,rfl⟩
      rcases chainShiftJetEntry (J:=J) a u (i,Multiplicative.ofAdd y) (j,Multiplicative.ofAdd y) with h|⟨_,h|h⟩
      · rw [h,map_zero]; exact (Real.exp_pos _).le
      · rw [h,map_one]; exact Real.one_le_exp (hb' v)
      · exact vf v _ h
    · rintro v _ ⟨u,i,j,rfl⟩
      rcases chainShiftJetEntry (J:=J) a u (i,Multiplicative.ofAdd y) (j,Multiplicative.ofAdd y) with h|⟨_,h|h⟩
      · rw [h,map_zero,norm_zero]; exact (Real.exp_pos _).le
      · rw [h,map_one,norm_one]; exact Real.one_le_exp (hl' v)
      · exact va v _ h
  · intro u i j h
    exact (chainShiftJetEntry (J:=J) a u i j).resolve_right (fun he => h he.1)
  · intro v u y hy i j
    rcases chainShiftJetEntry (J:=J) a u (i,Multiplicative.ofAdd y) (j,Multiplicative.ofAdd y) with h|⟨_,h|h⟩
    · rw [h,map_zero,norm_zero]; positivity
    · rw [h,map_one,norm_one]; exact Real.one_le_rpow (by norm_num) (hr' v)
    · exact inf v y hy _ h
  · intro incidence g hg hi
    refine ⟨f ⟨g,hg,hi⟩,hf _,cost _,?_⟩
    intro v u y hy i j
    rcases chainShiftJetEntry (J:=J) a u (i,Multiplicative.ofAdd y) (j,Multiplicative.ofAdd y) with h|⟨_,h|h⟩
    · rw [h,map_zero]; positivity
    · rw [h,map_one]; exact Real.one_le_rpow (by norm_num) (hf _ v)
    · exact fin ⟨g,hg,hi⟩ v y hy _ h
#print axioms chainShiftJetRaw
end Q484.HeightFull
