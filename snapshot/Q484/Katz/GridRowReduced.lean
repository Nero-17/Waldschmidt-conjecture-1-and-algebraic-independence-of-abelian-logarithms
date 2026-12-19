import Q484.Katz.GridRowCosts
import Q484.Katz.Entry77JetPoint
import Q484.SignedFull.DirectPsiRowCost
import Q484.SignedFull.DirectPsiRowIntegral
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter Q484.Katz
open Q484.Height.MarkedProjection Q484.CrystalFull

theorem entry77RowCases {F : Type} [Field F] (v : Values (F:=F) Entry77Labels) (ok : Prop)
    (f : F → Prop) (h0 : f 0) (h1 : f 1) (hx : f v.X)
    (hw : ∀ i, f (v.W i)) (hw' : ∀ i, f (v.W' i)) (hb : ∀ i, f (v.B i)) :
    ∀ j, f (ratio (point ok v) j) := by
  rintro ⟨t,j⟩
  by_cases h : ok
  · cases j with
    | none => simpa [ratio,point,denom,h] using h1
    | some j =>
      simp only [ratio,point,denom,h,if_true,div_one]
      rcases j with x | ⟨i,l⟩ | ⟨⟨i,y⟩,l⟩
      · exact hx
      · fin_cases l
        · exact hb i
        · exact hw i
        · exact hw' i
      · exact Empty.elim y
  · simpa [ratio,denom,point,h] using h0

variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem entry77GridRowReduced [IsEmpty I] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin (d+1) ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S K : Type} [Fintype S] [Field K] [Algebra K F],
    ∀ (J : ℕ) (pol : S → MvPolynomial Entry77Vars K)
      (vec : Fin (d+1) → Entry77Vars → MvPolynomial Entry77Vars K)
      (v : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=F) Entry77Labels)
      (ok : Multiplicative (Fin (d+1) → ZMod N) → Prop)
      (B' z : ℕ) (hB' : 1 ≤ B') (hz : 0 < z)
      (hx : ∀ (σ : F →+* ℂ) y, ‖σ (v y).X‖ ≤ (B':ℝ))
      (hw : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B':ℝ))
      (hw' : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B':ℝ))
      (hb : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B':ℝ))
      (hxI : ∀ y, IsIntegral ℤ ((z:F)*(v y).X))
      (hwI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W i))
      (hw'I : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W' i))
      (hbI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).B i)),
    let W := fun i j => MvPolynomial.map (algebraMap K F) (vec i j)
    ∀ (w : ℕ) (hwdeg : ∀ i j, (W i j).totalDegree ≤ w)
    (G C : ℝ) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (Z : Ideal (𝓞 F)) (hZ : Z ≠ ⊥)
    (hW : ∀ i j m, IdealClears Z ((W i j).coeff m))
    (bits E : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : K) (hii : ρ (algebraMap K F ii) = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:K)^bits * (pol u).coeff j = (x:K)+(y:K)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : K →+* ℂ) u j, ‖ψ ((pol u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (pol u).totalDegree ≤ E)
    (hrec : ∀ (t : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm t))
      ∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hfieldMass : ∀ (t : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map t.embedding (W i j)) ≤ C)
    (hrecv : max (Real.log z) (G + w*Real.log z + Real.log q) ≤ R^a)
    (hden : normalizedLogNorm Z + ((w:ℝ)+1)*Real.log z ≤ R^a)
    (harch : Real.log B'+psiRawSlope (d+1) (Fintype.card Entry77Vars) w C (Real.log B')+
      (((d+1:ℕ):ℝ)+1)*Real.log 2 ≤ R^a),
    jetRowCosts (I:=Multiplicative (Fin (d+1) → ZMod N)) q place J
      (fun s y k (_ : Unit) => Q484.HeightFull.jetAtPoint (denom Entry77Labels) vec pol (point (ok y) (v y)) s k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  obtain ⟨c,hc,hev⟩ := entry77GridRowCosts q place Unit (P Entry77Labels) scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y _ F _ _ _ _ hfield S K _ _ _ J pol vec v ok B' z hB' hz hx hw hw' hb hxI hwI hw'I hbI
    W w hwdeg G C hG hC Z hZ hW bits E G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hrec hfieldMass hrecv hden harch
  let D := Ideal.span {(z : 𝓞 F)}
  have hn : D ≠ ⊥ := natCast_span_ne_bot hz
  have hB : (1:ℝ) ≤ B' := by exact_mod_cast hB'
  have hU := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast hz)
  have hA := Real.log_nonneg hB
  have hI (y) := entry77RowCases (v y) (ok y) (fun x => IsIntegral ℤ ((z:F)*x))
    (by simpa using (isIntegral_zero : IsIntegral ℤ (0 : F)))
    (by simpa using (isIntegral_natCast z : IsIntegral ℤ (z : F))) (hxI y) (hwI y) (hw'I y) (hbI y)
  have hArchValue (t : InfinitePlace F) (y) :
      ∀ j, ‖t.embedding (ratio (point (ok y) (v y)) j)‖ ≤ Real.exp (Real.log B') := by
    rw [Real.exp_log (by linarith : 0 < (B':ℝ))]
    exact entry77RowCases (v y) (ok y) (fun x => ‖t.embedding x‖ ≤ (B':ℝ))
      (by simp) (by simpa using hB) (hx _ y) (hw _ y) (hw' _ y) (hb _ y)
  have hD : normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm D ≤ R^a := by
    unfold D
    rw [normalizedLogNorm_natCast]
    exact hden
  refine hi (F:=F) hfield J pol (denom Entry77Labels) vec
    (fun y => point (ok (.ofAdd y)) (v (.ofAdd y))) w hwdeg (R^a) G (Real.log z) C hG hU hC
    (fun _ => ∅) (fun _ => ∅) (fun _ => D) D Z (fun _ => hn) hn hZ
    (fun y j => idealClears_natCast (hI (.ofAdd y) j)) hW (fun _ _ _ _ => le_rfl)
    bits E G₀ (fun _ _ => Real.log B') (fun _ => Real.log B') ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg
    ?_ (le_max_left _ _ |>.trans hrecv) (le_max_right _ _ |>.trans hrecv) le_rfl
    (fun _ _ => hA) (fun _ => hA) hfieldMass (fun t y => hArchValue t (.ofAdd y)) (fun t y _ => hArchValue t (.ofAdd y))
    (fun _ => hD) hD ?_ (fun _ => harch) ?_ ?_ (fun _ _ _ => ∅) ?_ ?_
  · intro t y _ σ
    refine ⟨hrec t,?_⟩
    intro j
    let x := ratio (point (ok (.ofAdd y)) (v (.ofAdd y))) j
    have hx' : ‖σ ((z:F)*x)‖ ≤ 1 := integral_norm_le_one σ (⟨_,hI (.ofAdd y) j⟩ : 𝓞 F)
    rw [map_mul,map_natCast,norm_mul] at hx'
    rw [Real.exp_log (Nat.cast_pos.mpr hz)]
    have hp := psiRowNat (Fact.out : q.Prime) (receive_norm_cast F q place ((receivingIndex F place).symm t)) z hz
    exact ((le_inv_mul_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hz.ne'))).mpr hx').trans
      (by rw [mul_one]; exact hp)
  · intro y
    rw [psiRowCost_const,psiRowCost_const]
    exact harch
  · simp
  · simp
  · simp
  · simp
#print axioms entry77GridRowReduced
end Q484.Signed.Direct
