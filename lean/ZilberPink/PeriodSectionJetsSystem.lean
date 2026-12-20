import ZilberPink.PeriodSectionJetsNecessity

/-!
# The section-jet test for a moving Lie system

Every bounded adaptation of a splitting of the normalized
extension gives the same arithmetic criterion.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation AffineLine
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

structure System where
  splitting : (D.moving.variation.planeAtlas (line_curve P)).Splitting
  Q : PolMat D.s
  degree : DegreeLE Q (flagBound D.s P.card)
  basis : ∀ t, (evaluate Q t).det ≠ 0
  adapted : (Global.reframe splitting.frame Q basis).Adapted

theorem exists_system : Nonempty (System D) := by
  obtain ⟨E⟩ := (D.moving.variation.planeAtlas (line_curve P)).exists_splitting
  obtain ⟨B,hb,hn,ha⟩ := bounded_adaptation E
  exact ⟨⟨E,B,hb,hn,ha⟩⟩

variable {D} (E : System D)

def System.data : Data D.s :=
  (Global.reframe E.splitting.frame E.Q E.basis).operationData (D.E.adjointMap ℂ)

theorem System.presents : Presents D D.moving.variation.label E.data := presents_operationData D _ E.adapted

def System.frame : Frame P (Global.connection E.splitting.frame) E.data (flagBound D.s P.card) := by
  have h := E.degree.inverse E.basis
  let R := h.choose
  have hr (z) : evaluate R z = (evaluate E.Q z)⁻¹ := h.choose_spec.2 z
  have k := Global.horizontal_reframe E.splitting.frame E.Q E.basis
  refine ⟨E.Q,R,E.degree,h.choose_spec.1,k,?_,?_,?_⟩
  · rw [show evaluate R = fun z => (evaluate E.Q z)⁻¹ from funext hr]
    exact k.inverse fun z _ => E.basis z
  · intro z
    rw [hr,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (E.basis z))]
  intro z
  rw [hr,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.basis z))]

theorem System.numerators : ∃ N, Numerator P E.data N ∧ BoundedBy N (operationBound D.s P.card) := by
  have hk (k : Option (Fin D.s)) : ∃ N : PolMat D.s, DegreeLE N (operationBound D.s P.card) ∧
      ∀ t ∉ P, evaluate N t = poles P t • E.data k t := by
    cases k with
    | none =>
      obtain ⟨N,hN,he⟩ := Global.bounded_connection E.Q E.basis E.splitting E.degree
      refine ⟨N,hN.mono ?_,he⟩
      unfold operationBound
      gcongr <;> omega
    | some i => exact Global.bounded_transformed E.Q E.basis (D.E.adjointMap ℂ) E.splitting E.degree D.flat_bracket i
  choose N hN he using hk
  exact ⟨N,he,hN⟩

theorem System.width (i j : Fin D.s) :
    E.splitting.degree i - E.splitting.degree j ≤ (2*D.s*(3*P.card+2):ℕ) := by
  have hi := (abs_le.mp (degree_bound E.splitting i)).2
  have hj := (abs_le.mp (degree_bound E.splitting j)).1
  push_cast
  linarith only [hi,hj]

def System.Algebraic (S : Finset ℂ) := E.frame.Algebraic S D.moving.variation.label E.splitting.degree

theorem System.arithmetic_iff {S : Finset ℂ} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P)
    (hn : P.card + operationBound D.s P.card + 2*gaugeBound D.s P.card < S.card) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ E.Algebraic S := by
  rw [E.presents.exists_iff_model]
  obtain ⟨N,hN,hd⟩ := E.numerators
  exact ⟨E.frame.algebraic_of_arithmetic hp hs ho (LogDegree.normalSplit_of_splitting E.splitting),
    E.frame.arithmetic_of_algebraic hp hs ho E.width hN hd E.presents.1 hn⟩

def sample (P : Finset ℂ) (r : ℕ) := nodes P (operationBound r P.card) (gaugeBound r P.card)

theorem sample_algebraic (P : Finset ℂ) (r : ℕ) : ∀ t ∈ sample P r, IsAlgebraic ℚ t := by
  intro t ht
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
  exact algebraic_of_finite_orbit ((Set.finite_singleton (n:ℂ)).subset
    (by rintro _ ⟨σ,rfl⟩; exact Set.mem_singleton_iff.mpr (map_natCast σ n)))

theorem System.arithmetic_iff_sample (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    (∃ U, Presents D D.moving.variation.label U ∧ Defined P U) ↔ E.Algebraic (sample P D.s) :=
  E.arithmetic_iff hp (sample_algebraic P D.s) (nodes_off P _ _) (nodes_card P _ _)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
