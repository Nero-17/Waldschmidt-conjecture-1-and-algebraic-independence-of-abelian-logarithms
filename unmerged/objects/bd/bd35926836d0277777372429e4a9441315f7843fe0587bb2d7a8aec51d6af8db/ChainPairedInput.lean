import Q484.SingleCrystal.ChainPairedBounds
import Q484.AddChange.LetterSum

namespace Q484.JointCrystal
open Q484.MovingCompare Q484.Local Q484.Smooth Q484.PositiveSection NumberField Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {J A P : Type} [Fintype P] [Nonempty P] [DecidableEq P]
    [Fintype J] [DecidableEq J] [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem curvePairedLoci (e : Equiv.Perm J)
    (s t : ∀ S : Finset P, J → Finset (↥S → A)) (g : ℕ) (f : P → J → A)
    (hf : f ∉ (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (fun j => s S j ∪ t S (e.symm j))))) :
    f ∉ (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (s S))) ∧
    (fun i => f i ∘ e) ∉ (powersetCard (g+1) (univ : Finset P)).biUnion
      (fun S => incidenceSamples S (productLoci (t S))) := by
  constructor
  · intro h
    obtain ⟨S,hs,hS⟩ := mem_biUnion.mp h
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp (mem_filter.mp hS).2
    exact hf (mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
      ⟨j,hj,mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_filter.mp hm).2⟩⟩⟩⟩)
  · intro h
    obtain ⟨S,hs,hS⟩ := mem_biUnion.mp h
    obtain ⟨j,_,hm⟩ := mem_biUnion.mp (mem_filter.mp hS).2
    apply hf
    refine mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
      ⟨e j,mem_univ _,mem_filter.mpr ⟨mem_univ _,mem_union_right _ ?_⟩⟩⟩⟩
    rw [e.symm_apply_apply]
    exact (mem_filter.mp hm).2

theorem curvePairedInput {F S T I D : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {N g C₁ C₂ c₁ c₂ c q m exponent : ℕ} {R : ℝ} {recv : Finset (FinitePlace F)}
    {a b : (J → A) ↪ I} (e : Equiv.Perm J) (he : ∀ v, b (v ∘ e) = a v)
    {X : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F}
    {Y : T → Matrix (D × Multiplicative I) (D × Multiplicative I) F}
    (x : CurveHalf P N g C₁ c₁ (2*q) a recv m exponent R X)
    (y : CurveHalf P N g C₂ c₂ (2*q) b recv m exponent R Y)
    (fw : complexBallApproximation F) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
    (hR : 2 ≤ R) (hN : 0 < N) (hg : 0 < g) (hA : Fintype.card A = N ^ (2*g))
    (hq : 0 < q) (hc : c ≤ Fintype.card P) (hcg : Fintype.card J*g ≤ c) (hc' : c₁+c₂ ≤ c)
    (hi : 3*((Fintype.card P).choose (g+1)*(Fintype.card J*(C₁+C₂))) < N^2)
    (hp : 3*(Fintype.card P * Fintype.card P) < Fintype.card (J → A))
    (ht : 3*(((recv.card+Fintype.card (InfinitePlace F))*Fintype.card I)*(Fintype.card P).choose c) < q^c) :
    Nonempty (CurveShiftInput m (exponent+1) c R (Sum.elim X Y)) := by
  letI := x.finiteLetters
  letI := y.finiteLetters
  let perm : Equiv.Perm (J → A) := Equiv.arrowCongr e.symm (Equiv.refl _)
  let pull := fun f : P → J → A => perm ∘ f
  have paired {u v : ℝ} (hu : u ≤ m*R^(exponent+72)) (hv : v ≤ m*R^(exponent+72)) :
      u+v ≤ m*R^(exponent+1+72) := by
    rw [show exponent+1+72 = exponent+72+1 by omega,pow_succ,← mul_assoc]
    have h0 : 0 ≤ R := by linarith
    calc
      _ ≤ m*R^(exponent+72) + m*R^(exponent+72) := add_le_add hu hv
      _ = m*R^(exponent+72)*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)
  refine ⟨{
    J := J,A := A,P := P,fw := fw,hsz := hsz,N := N,g := g,C := C₁+C₂,
    hN := hN,hg := hg,hA := hA,embed := a,loci := fun s j => x.loci s j ∪ y.loci s (e.symm j),
    hbad := ?_, recv := recv,q := q,hq := hq,hc := hc,hcg := hcg,hi := hi,hp := hp,ht := ht,
    accept := fun v i => x.accept v i ∧ y.accept v i, arch := fun v i => x.arch v i ∧ y.arch v i,
    good := fun f v i => x.good f v i ∧ y.good (pull f) v i,ha := ?_,hw := ?_,other := ?_,
    B := x.B+y.B,H := x.H+y.H,hh := add_nonneg x.hh y.hh,hb := ?_,row := ?_,block := ?_,
    aa := fun v => x.aa v + y.aa v,aMax := x.aMax+y.aMax,Hbudget := x.Hbudget+y.Hbudget,
    haa := fun v => add_nonneg (x.haa v) (y.haa v),hmax := fun v => add_le_add (x.hmax v) (y.hmax v),
    harch := ?_, hfin := ?_,hpos := add_nonneg x.hpos y.hpos,h₁ := paired x.h₁ y.h₁,
    h₂ := by rw [Nat.cast_add]; exact paired x.h₂ y.h₂,h₃ := paired x.h₃ y.h₃ }⟩
  · intro s hs j
    rw [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (x.hbad s hs j) (y.hbad s hs _))
  · intro v i
    have zzz := curvePairedTest (x.accept v) (y.accept v) (fun z => i+a z) (fun z => i+b z)
      perm (fun z => congrArg (i+·) (he z)) (x.ha v i) (y.ha v i)
    convert zzz using 1
    congr 2 <;> first | apply Subsingleton.elim | (ext; simp only [mem_filter])
  · intro v i
    have zzz := curvePairedTest (x.arch v) (y.arch v) (fun z => i+a z) (fun z => i+b z)
      perm (fun z => congrArg (i+·) (he z)) (x.hw v i) (y.hw v i)
    convert zzz using 1
    congr 2 <;> first | apply Subsingleton.elim | (ext; simp only [mem_filter])
  · intro _ f hf inj
    obtain ⟨hx,hy⟩ := curvePairedLoci e x.loci y.loci g f hf
    obtain ⟨ax,bx⟩ := x.other f hx inj
    obtain ⟨ay,by'⟩ := y.other (pull f) hy (perm.injective.comp inj)
    refine ⟨fun v i h => ⟨ax v i h.1,ay v i h.2⟩,?_⟩
    intro v hv i
    have hy' := by' v hv i
    have eq (j : P) : b (pull f j) = a (f j) := he _
    simp_rw [eq] at hy'
    have zzz := (curvePairedBad (fun j => x.good f v (i+a (f j)))
      (fun j => y.good (pull f) v (i+a (f j)))).trans ((Nat.add_le_add (bx v hv i) hy').trans hc')
    convert zzz using 1
    congr 2 <;> first | apply Subsingleton.elim | (ext; simp only [mem_filter])
  · rw [Nat.cast_add,mul_add,add_mul]
    linarith only [x.hb,y.hb,curveBallNonneg F]
  · intro i
    refine (curvePairedEnvelope (x.row i) (y.row i)).mono ?_ le_rfl
    rintro _ ⟨_|(s|t),k,r,rfl⟩
    · exact Or.inl ⟨none,k,r,rfl⟩
    · exact Or.inl ⟨some s,k,r,rfl⟩
    · exact Or.inr ⟨some t,k,r,rfl⟩
  · rintro (_|(s|t)) i j h
    · exact x.block none i j h
    · exact x.block (some s) i j h
    · exact y.block (some t) i j h
  · rintro v (_|(s|t)) i h k r
    · exact (x.harch v none i h.1 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right (y.haa v)))
    · exact (x.harch v (some s) i h.1 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right (y.haa v)))
    · exact (y.harch v (some t) i h.2 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_left (x.haa v)))
  · intro _ f hf inj
    obtain ⟨hx,hy⟩ := curvePairedLoci e x.loci y.loci g f hf
    obtain ⟨u,hu,cu,vu⟩ := x.hfin f hx inj
    obtain ⟨v,hv,cv,vv⟩ := y.hfin (pull f) hy (perm.injective.comp inj)
    refine ⟨fun l => u l+v l,fun l => add_nonneg (hu l) (hv l),?_,?_⟩
    · intro s
      rw [curvePairedCost]
      exact add_le_add (cu s) (cv s)
    · rintro l (_|(s|t)) i h k r
      · exact (vu l none i h.1 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right (hv l)))
      · exact (vu l (some s) i h.1 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right (hv l)))
      · exact (vv l (some t) i h.2 k r).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_left (hu l)))

#print axioms curvePairedInput
end Q484.JointCrystal
