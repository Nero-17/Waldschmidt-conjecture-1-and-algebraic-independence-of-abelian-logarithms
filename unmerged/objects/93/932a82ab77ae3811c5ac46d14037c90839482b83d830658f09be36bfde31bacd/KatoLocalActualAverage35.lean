import Q484.SignedFull.KatoLocalExtend34
namespace Q484.Signed
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
def katoLocalSquare35 (p : ℕ) [Fact p.Prime] {D U B E : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup B] [AddCommGroup E]
    (c : B →+ D) (C : E →+ U) (L : D →+ U) (upper : B →+ E) : Prop :=
    ∀ {H V Y Z : Type} [AddCommGroup H] [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℤ_[p] D] [Module ℤ_[p] U] [Module ℤ_[p] H] [Module ℤ_[p] V]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) U]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H) (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g]
    [Module ℚ_[p] Y] [Module ℚ_[p] Z]
    [Module (PowerSeries ℤ_[p]) B] [Module (PowerSeries ℤ_[p]) Y]
    (up : B →ₗ[PowerSeries ℤ_[p]] Y)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) up]
    (topLoc : E →+ Z) (cor : Y →ₗ[ℚ_[p]] H) (localCor : Z →ₗ[ℚ_[p]] V)
    (upperLoc : Y →ₗ[ℚ_[p]] Z)
    (_ : ∀ b, cor (up b) = f (c b))
    (_ : ∀ b, localCor (topLoc b) = g (C b))
    (_ : ∀ b, upperLoc (up b) = topLoc (upper b))
    (lin : ∀ (a : PowerSeries ℤ_[p]) b, L (a • b) = a • L b),
    ∃ rationalLoc : H →ₗ[ℚ_[p]] V,
      (∀ b, g (L b) = rationalLoc (f b)) ∧
      ∀ y, rationalLoc (((↑(p-1) : ℚ_[p])⁻¹) • cor y) =
        ((↑(p-1) : ℚ_[p])⁻¹) • localCor (upperLoc y)

theorem katoLocalSquareOfCor35 (p : ℕ) [Fact p.Prime] {D U B E : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup B] [AddCommGroup E]
    (c : B →+ D) (C : E →+ U) (L : D →+ U) (upper : B →+ E)
    (sq : ∀ b, L (c b) = C (upper b)) : katoLocalSquare35 p c C L upper := by
  unfold katoLocalSquare35
  intro H V Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g _ _
    _ _ _ _ up _ topLoc cor localCor upperLoc hc hC hU lin
  let loc : D →ₗ[PowerSeries ℤ_[p]] U := { L with map_smul' := lin }
  obtain ⟨r,hr,_⟩ := katoLocalExtend34 (p := p) f g loc
  have comm (b : D) : g (L b) = r (f b) := hr b
  refine ⟨r,comm,?_⟩
  intro y
  exact katoLocalAverage34 (p := p) up f.toAddMonoidHom c cor hc r
    (localCor.comp upperLoc) (fun b => by
      change r (f (c b)) = localCor (upperLoc (up b))
      rw [← comm, sq, hU, hC]) y

theorem katoLocalActualAverage35 (p : ℕ) [Fact p.Prime] {G D : ℕ → Type} {Δ M : Type} [Group Δ] [Fintype Δ]
    [∀ n, Group (G n)] [∀ n, Group (D n)] [AddCommGroup M]
    [∀ n, DistribMulAction (G n) M] [∀ n, DistribMulAction (D n) M]
    [∀ n, TopologicalSpace (G n)] [∀ n, TopologicalSpace (D n)]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [∀ n, ContinuousSMul (G n) M]
    (π : ∀ n, G n →* Δ) (i : ∀ n, D n →* G n) (hi : ∀ n, Continuous (i n))
    (act : ∀ n x (m : M), i n x • m = x • m)
    (s : ∀ n, Δ → D n) (hs : ∀ n x, π n (i n (s n x)) = x)
    (t : ∀ n, Δ → G n) (ht : ∀ n x, π n (t n x) = x)
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (l : ∀ n, katoHOne22 (D (n+1)) M →+ katoHOne22 (D n) M)
    (v : ∀ n, katoHOne22 ((π (n+1)).comp (i (n+1))).ker M →+
      katoHOne22 ((π n).comp (i n)).ker M)
    (r : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
    (c : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)
    (R : katoCompatible22 (A := fun n => katoHOne22 (D n) M) l →+ katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v)
    (C : katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v →+ katoCompatible22 (A := fun n => katoHOne22 (D n) M) l)
    (L : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (D n) M) l)
    (U : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 ((π n).comp (i n)).ker M) v)
    (cn : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (G n) M)
    (Cn : ∀ n, katoHOne22 ((π n).comp (i n)).ker M →+ katoHOne22 (D n) M)
    (hc : ∀ b n, (c b).val n = cn n (b.val n))
    (hC : ∀ b n, (C b).val n = Cn n (b.val n))
    (rep : ∀ n (b : katoHOne22 (π n).ker M) (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
      (cn n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) (t n) (ht n) f))
    (Rep : ∀ n (b : katoHOne22 ((π n).comp (i n)).ker M) (f : ((π n).comp (i n)).ker → M), b.val = QuotientAddGroup.mk f →
      (Cn n b).val = QuotientAddGroup.mk
        (katoTransfer22 ((π n).comp (i n)) (s n) (hs n) f))
    (hr : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) (f : G n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((r b).val n).val = QuotientAddGroup.mk (fun x : (π n).ker => f x))
    (hR : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (D n) M) l) (f : D n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((R b).val n).val = QuotientAddGroup.mk (fun x : ((π n).comp (i n)).ker => f x))
    (hL : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d) (f : G n → M), (b.val n).val = QuotientAddGroup.mk f →
      ((L b).val n).val = QuotientAddGroup.mk (fun x => f (i n x)))
    (hU : ∀ n (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
      ((U b).val n).val = QuotientAddGroup.mk
        (fun x : ((π n).comp (i n)).ker => f ⟨i n x,x.property⟩)) :
    (∀ b, U (r b) = R (L b)) ∧ (∀ b, L (c b) = C (U b)) ∧ katoLocalSquare35 p c C L U := by
  have sq := katoLocalActual27 π i hi act s hs t ht d u l v r c R C L U cn Cn hc hC rep Rep hr hR hL hU
  exact ⟨sq.1,sq.2,katoLocalSquareOfCor35 p c C L U sq.2⟩
#print axioms katoLocalActualAverage35
end Q484.Signed
