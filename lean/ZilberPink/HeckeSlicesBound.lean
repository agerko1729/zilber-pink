import ZilberPink.HeckeSlicesProjection

/-!
# Uniform control of the moving slots when the frozen slots project dominantly
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine MvPolynomial
noncomputable section
variable {k l : ℕ} {Z Y : Subvariety (power k).X}

def Proper (Y : Subvariety (power k).X) (P : Subvariety (power k).X → Prop) : Prop :=
  ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
    ∀ Z ≤ Y, P Z → (joint k).V.data.e Z = 0 → (Z : Set (power k).X) ⊆ D

theorem Proper.pull {P : Subvariety (power k).X → Prop} (r : Fin l → Fin k)
    {Q : Subvariety (power l).X → Prop} (h : Proper (project r Y) Q) (ht : ∀ Z, P Z → Q (project r Z)) :
    Proper Y P := by
  obtain ⟨D,hD,hn,h⟩ := h
  obtain ⟨hc,hh⟩ := pull_proper r hD hn
  refine ⟨_,hc,hh,fun Z hz hp he x hx => ?_⟩
  exact h _ (closure_mono (image_mono hz)) (ht Z hp) (project_zero r he) (subset_closure ⟨x,hx,rfl⟩)

theorem Proper.union {I : Type} [Finite I] {P : Subvariety (power k).X → Prop}
    {Q : I → Subvariety (power k).X → Prop} (h : ∀ i, Proper Y (Q i)) (ht : ∀ Z, P Z → ∃ i, Q i Z) : Proper Y P := by
  choose D hD hn he using h
  obtain ⟨hc,hp⟩ := bounds_union (fun i => ⟨hD i,hn i⟩)
  refine ⟨_,hc,hp,fun Z hz hh hd => ?_⟩
  obtain ⟨i,hi⟩ := ht Z hh
  exact (he i Z hz hi hd).trans (subset_iUnion _ i)

theorem Proper.of_le_two (hy : (joint k).V.data.a Y ≤ 2) (hd : 0 < (joint k).V.data.e Y) :
    Proper Y (fun _ => True) := by
  obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite
    ((ordinary_decomposition k).finite_optima_of_domain_le_two (origin.slot_regular line k) hy)
  exact ⟨D,hD,hn.not_ge,fun Z h _ he' => he Z h (he'.trans_lt hd)⟩

theorem dimension_whole (k : ℕ) : sdim (whole (power k).X) = k := by
  rw [origin.dim_power,origin_dimension,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one,zero_add]

theorem positive_of_proper (hy : (joint k).V.data.a Y = k) (hne : Y ≠ whole (power k).X) :
    0 < (joint k).V.data.e Y := by
  have ht := sdim_strictMono (power k).smooth.1 (lt_of_le_of_ne (le_whole _) hne)
  rw [dimension_whole] at ht
  rw [Variation.source_defect_sdim,hy]
  exact sub_pos.mpr ht

theorem project_relation {Z : Subvariety (power k).X} {p : PrimeChart.Pol k} (ht : Relation p Z)
    {x : (power k).X} (hx : x ∈ (Z : Set (power k).X)) {S : Set (Fin k)} (hS : S ⊆ frozen Z) :
    Relation (slice Sᶜ (Invariants x) p) (project (places Sᶜ) Z) := by
  apply closure_minimal _ (closed_test _)
  rintro _ ⟨y,hy,rfl⟩
  change eval (Invariants (projection (places Sᶜ) y)) (slice Sᶜ (Invariants x) p) = 0
  rw [project_invariants,eval_slice_of_agree]
  · exact ht y hy
  exact fun i hi => frozen_agree hx hy (hS (not_not.mp hi))

theorem proper_of_dominant (hy : (joint k).V.data.a Y = k) (hd : 0 < (joint k).V.data.e Y)
    (S : Set (Fin k)) (hs : project (places S) Y = whole (power (Nat.card S)).X) :
    Proper Y (fun Z => frozen Z = S) := by
  rw [Variation.source_defect_sdim,hy] at hd
  obtain ⟨p,hp,hY⟩ := exists_j_relation (origin.slot_regular line k) (Y:=Y) (sub_pos.mp hd)
  let m := Nat.card (Sᶜ : Set (Fin k))
  let e := places Sᶜ
  let M := restrictTotalDegree (Fin m) ℂ p.totalDegree
  obtain ⟨D,hD,hn,h⟩ := uniform_bound (project_full e (places_injective Sᶜ) hy) M
  obtain ⟨q,hq,hbad⟩ := slice_bad S hp
  have hne : ¬ (project (places S) Y : Set (power (Nat.card S)).X) ⊆ {z | eval (Invariants z) q = 0} := by
    rw [hs]
    intro he
    apply hq
    refine MvPolynomial.funext fun u => ?_
    obtain ⟨x,rfl⟩ := surjective_invariants _ u
    exact (he (mem_univ x)).trans (map_zero _).symm
  obtain ⟨hc,hr⟩ := bounds_join (pull_proper e hD hn) (pull_proper _ (closed_test _) hne)
  refine ⟨_,hc,hr,fun Z hz hS he x hx => ?_⟩
  let f := slice Sᶜ (Invariants x) p
  by_cases hb : f = 0
  · right
    change eval (Invariants (projection (places S) x)) q = 0
    rw [project_invariants]
    exact hbad _ hb
  left
  have hm : f ∈ M := (mem_restrictTotalDegree _ _ _).mpr (degree_slice _ _ _)
  have ht : Relation f (project e Z) := project_relation (fun y hy => hY y (hz hy)) hx hS.ge
  exact h _ (project_moves hS.le) (project_zero e he) f hm hb ht (subset_closure ⟨x,hx,rfl⟩)

end
end ZilberPink.Legendre.HeckeExcess
