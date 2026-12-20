import ZilberPink.HeckeLiftDetect
import ZilberPink.HeckeLiftFinite

/-!
# Finitely many curves over matching, nonconstant input pairs
-/

namespace ZilberPink.Legendre.HeckeLift

open Set Function Coordinates AffineLine HeckeDrive HeckeNull DisjointCusp
open TriangleCusp (js closed_pair)
noncomputable section
variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Y Z : Subvariety S.X}
    (hf : ∀ i, S.M.RegularInCharts Factors.line.M (f i))

def matching (f : Fin 4 → S.X → Space twice) (k l : Fin 4) (n : ℕ) : Set S.X :=
  {x | CM.Correspondence n (js f x k) (js f x l)}

include hf in
theorem finite_fixed (hd : sdim Y ≤ 2) (he : ∃ x ∈ (Y : Set S.X), Free (Factors.values f x))
    {k l : Fin 4} (hkl : k ≠ l) {n : ℕ} (hn : 0 < n) :
    {Z : Subvariety S.X | Z ≤ Y ∧ sdim Z = 1 ∧ (Z : Set S.X) ⊆ matching f k l n}.Finite := by
  obtain ⟨x,hx,hr⟩ := he
  have hm : ¬ (Y : Set S.X) ⊆ matching f k l n := fun h => hr.2 _ _ hkl
    ((IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn,h hx⟩)
  have hb : Bound Y (fun Z => (Z : Set S.X) ⊆ matching f k l n) :=
    ⟨_,closed_pair hf hn k l,hm,fun _ _ _ h => h⟩
  exact hb.finite.subset (by rintro Z ⟨hz,hz',he⟩;exact ⟨hz,by omega,he⟩)

namespace Chart

variable (L : Chart f Y) {i : L.Indices}

def output (i : L.Indices) : Fin 4 → ℂ × ℂ → ℂ := ![Prod.fst,Prod.snd,L.branch i.1,L.branch i.2]

theorem pos_output (k : Fin 4) {t : ℂ × ℂ} (ht : t ∈ L.U ×ˢ L.V) : 0 < (L.output i k t).im := by
  fin_cases k
  · exact L.posU _ ht.1
  · exact L.posV _ ht.2
  · exact L.positive _ _ ht
  · exact L.positive _ _ ht

theorem fixed {H : Set Param} (h : ∀ q ∈ H, ∃ Z, L.Detects Z i q)
    {p : Param} (hp : p ∈ L.A) (hp' : p ∈ interior (closure H)) :
    ∃ (k l : Fin 4) (n : ℕ), k ≠ l ∧ 0 < n ∧ ∀ t ∈ L.U ×ˢ L.V,
      CM.Correspondence n (value (L.output i k t)) (value (L.output i l t)) := by
  have hd : Driven L.U L.V (L.branch i.1) (L.branch i.2) H := by
    intro q hq
    obtain ⟨_,ha,_,he⟩ := h _ hq
    exact ⟨he,(L.maps _ ha).2⟩
  have hh : ∃ k l : Fin 4, k ≠ l ∧ Fixed L.U L.V (L.output i k) (L.output i l) := by
    rcases hd.rigid L.openU L.openV L.connU L.convexV L.posU (L.analytic _) (L.analytic _) hp' (L.maps _ hp).2 with ha | ha | ha
    · exact ⟨2,3,by decide,ha⟩
    · exact ⟨1,2,by decide,ha⟩
    · exact ⟨1,3,by decide,ha⟩
  obtain ⟨k,l,hkl,M,hr,hm,he⟩ := hh
  obtain ⟨n,hn,hc⟩ := degree_of_rational hr hm
  exact ⟨k,l,n,hkl,hn,fun _ ht => hc _ _ (L.pos_output k ht) (L.pos_output l ht) (he _ ht.1 _ ht.2)⟩

include hf in
theorem supported {k l : Fin 4} {n : ℕ} (hn : 0 < n) (hd : sdim Z ≤ 1)
    (hm : ∀ t ∈ L.U ×ˢ L.V, CM.Correspondence n (value (L.output i k t)) (value (L.output i l t)))
    {p : Param} (hp : L.Detects Z i p) : (Z : Set S.X) ⊆ matching f k l n := by
  by_contra h
  have hs := S.M.finite_proper_curve hd (Z.isClosed.inter (closed_pair hf hn k l)) inter_subset_left
    (fun he => h (he.trans inter_subset_right))
  apply hp.2.1
  refine (value_fiber (hs.image (fun x => js f x 0)).countable).mono ?_
  rintro z ⟨hz,x,hx,he,h₂,h₃⟩
  let t := (z,run p z)
  have ht : t ∈ L.U ×ˢ L.V := ⟨hz,(L.maps _ hp.1).2 hz⟩
  have hj (j) : value (L.output i j t) = js f x j := by
    fin_cases j
    · exact (congrFun he 0).symm
    · exact (congrFun he 1).symm
    · exact h₂
    · exact h₃
  have hm' := hm t ht
  rw [hj,hj] at hm'
  exact ⟨L.posU _ hz,x,⟨hx,hm'⟩,congrFun he 0⟩

end Chart

def carriers (f : Fin 4 → S.X → Space twice) (Y : Subvariety S.X) :=
  {Z | Z ≤ Y ∧ sdim Z = 1 ∧ Mate f Z ∧ ∃ n, Carries f Z n}

include hf in
theorem finite_carriers (hd : sdim Y ≤ 2) (he : ∃ x ∈ (Y : Set S.X), Free (Factors.values f x)) :
    (carriers f Y).Finite := by
  obtain ⟨L⟩ := exists_chart hf hd
  refine finite_of_detect (E:=Carries f) (D:=L.Detects) L.openA L.neA (fun _ hp => (L.maps _ hp).1)
    (fun _ h => h.2.2.2) ?_ ?_ ?_
  · intro n
    by_cases hn : 0 < n
    · refine (finite_fixed hf hd he (k:=0) (l:=1) (by decide) hn).subset ?_
      exact fun _ h => ⟨h.1.1,h.1.2.1,h.2.2.1⟩
    exact finite_empty.subset (fun _ h => (hn h.2.1).elim)
  · exact fun _ h _ h' _ ha hr ho => L.detect ha hr ho h.1 h' h.2.2.1
  rintro i ⟨p,hp,hp'⟩
  have h (q) (hq : q ∈ {q ∈ L.A | ∃ Z ∈ carriers f Y, L.Detects Z i q}) : ∃ Z, L.Detects Z i q :=
    let ⟨Z,_,hZ⟩ := hq.2
    ⟨Z,hZ⟩
  obtain ⟨k,l,n,hkl,hn,hc⟩ := L.fixed h hp hp'
  refine (finite_fixed hf hd he hkl hn).subset ?_
  rintro Z ⟨hz,q,_,hq⟩
  exact ⟨hz.1,hz.2.1,L.supported hf hn hz.2.1.le hc hq⟩

end
end ZilberPink.Legendre.HeckeLift
