import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69732
open scoped Classical
abbrev Cell := Fin 5 × Fin 5
abbrev Tab := Set Cell
abbrev G := Tab × Tab × Bool
def value (g : G) : Tab := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set Tab) (g : G) : Set Tab :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = value g}
def free : Set Tab := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
  (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
private theorem extract (gs : List (G)) (A : Set (Tab)) (D : Finset (Tab))
    (hd : ∀ u ∈ D, u ∈ gs.foldl step A) :
    ∃ P : Finset (Tab), (∀ u ∈ P, u ∈ A) ∧ P.card ≤ D.card + gs.length ∧
      ∀ B : Set (Tab), (∀ u ∈ P, u ∈ B) → ∀ u ∈ D, u ∈ gs.foldl step B := by
  classical
  induction gs generalizing A D with
  | nil => exact ⟨D, hd, by simp, fun _ h => h⟩
  | cons g gs ih =>
    obtain ⟨P,hP,hc,run⟩ := ih (step A g) D hd
    by_cases h : ∀ u ∈ P, u ∈ A
    · refine ⟨P,h,by simp only [List.length_cons]; omega,?_⟩
      intro B hB
      exact run (step B g) (fun u hu => Or.inl (hB u hu))
    · obtain ⟨u,hu,hbad⟩ : ∃ u ∈ P, u ∉ A := by simpa using h
      obtain ⟨h1,h2,hv⟩ := (hP u hu).resolve_left hbad
      subst u
      let Q := insert g.1 (insert g.2.1 (P.erase (value g)))
      refine ⟨Q,?_,?_,?_⟩
      · intro v hv
        simp only [Q,Finset.mem_insert,Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨hn,hv⟩
        · exact h1
        · exact h2
        · rcases hP v hv with ha | ha
          · exact ha
          · exact (hn ha.2.2).elim
      · have a := Finset.card_insert_le g.1 (insert g.2.1 (P.erase (value g)))
        have b := Finset.card_insert_le g.2.1 (P.erase (value g))
        have c := Finset.card_erase_add_one hu
        simp only [Q,List.length_cons]
        omega
      · intro B hB
        apply run (step B g)
        intro v hv
        by_cases eq : v = value g
        · exact Or.inr ⟨hB _ (by simp [Q]),hB _ (by simp [Q]),eq⟩
        · exact Or.inl (hB _ (by simp [Q,hv,eq]))
private theorem inherits (gs : List (G)) {A : Set (Tab)} {p q : Cell}
    (h : ∀ u ∈ A, p ∈ u → q ∈ u) : ∀ u ∈ gs.foldl step A, p ∈ u → q ∈ u := by
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro u hu hp
    rcases hu with hu | ⟨h1,h2,rfl⟩
    · exact h u hu hp
    · cases b : g.2.2 <;> simp only [value,b, if_true, if_false, Bool.false_eq_true,
        Set.mem_inter_iff, Set.mem_union] at hp ⊢
      · exact hp.imp (h _ h1) (h _ h2)
      · exact ⟨h _ h1 hp.1,h _ h2 hp.2⟩

inductive Tr where
  | leaf (a : Tab) : Tr
  | node (op : Bool) (a b : Tr) : Tr

noncomputable def tv : Tr → Tab := Tr.rec id (fun op _ _ a b => if op then a ∩ b else a ∪ b)
noncomputable def leaves : Tr → List Tab := Tr.rec (fun a => [a]) (fun _ _ _ a b => a ++ b)
noncomputable def rep (u : Tab) (s : Tr) : Tr → Tr := Tr.rec
  (fun a => if a = u then s else Tr.leaf a) (fun op _ _ a b => Tr.node op a b)
private theorem rep_val (t s : Tr) (u : Tab) (h : tv s = u) : tv (rep u s t) = tv t := by
  induction t with
  | leaf a => by_cases e : a = u <;> simp [rep,tv,e,h] <;> exact h
  | node op a b ia ib => cases op <;> change _ = _ <;> simp only [rep,tv] at * <;> simp_all
private lemma leaf_mono (t : Tr) (p q : Cell)
    (h : ∀ u ∈ leaves t, p ∈ u → q ∈ u) : p ∈ tv t → q ∈ tv t := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    cases op
    · exact fun h => h.imp ha hb
    · exact fun h => ⟨ha h.1,hb h.2⟩
def separates (P : Finset Tab) (R : Tab) :=
  ∀ p q : Cell, (∀ u ∈ P, p ∈ u → q ∈ u) → p ∈ R → q ∈ R
private lemma bound (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free) :
    8 ≤ (leaves t).toFinset.card + gs.length := by
  classical
  obtain ⟨P,hP,hc,run⟩ := extract gs free (leaves t).toFinset (by simpa using h)
  apply le_trans (lb P hP _) hc
  intro p q hp
  rw [← v]
  apply leaf_mono t p q
  intro u hu
  apply inherits gs (A := ↑P) hp u
  exact run _ (fun _ ht => ht) u (List.mem_toFinset.mpr hu)

private lemma repl_len (t s : Tr) (u : Tab) :
    (leaves (rep u s t)).length + (leaves t).count u =
    (leaves t).length + (leaves t).count u * (leaves s).length := by
  classical
  induction t with
  | leaf a => by_cases h : a = u <;> simp [rep,leaves,h,Ne.symm,eq_comm,Nat.add_comm]
  | node op a b ia ib =>
    simp only [rep,leaves,List.length_append,List.count_append,Nat.add_mul] at *
    omega
private lemma repl_mem (t s : Tr) (u v : Tab) (h : v ∈ leaves (rep u s t)) :
    (v ∈ leaves t ∧ v ≠ u) ∨ v ∈ leaves s := by
  classical
  induction t with
  | leaf a => by_cases e : a = u
              · right;simpa [rep,e] using h
              · left;have hv : v = a := by simpa [rep,leaves,e] using h
                exact ⟨by simp [leaves,hv],hv ▸ e⟩
  | node op a b ia ib =>
    rcases List.mem_append.mp h with ha | hb
    · exact (ia ha).imp_left (fun h => ⟨List.mem_append_left _ h.1,h.2⟩)
    · exact (ib hb).imp_left (fun h => ⟨List.mem_append_right _ h.1,h.2⟩)

private lemma nodup_of_le (l : List Tab) (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  apply (Multiset.dedup_card_eq_card_iff_nodup (m := (l : Multiset Tab))).mp
  exact Nat.le_antisymm (List.toFinset_card_le l) h

private theorem flatten (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free)
    (budget : (leaves t).length + gs.length ≤ 8) :
    ∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 8 := by
  classical
  have hc := bound R lb gs t v h
  have nodup : (leaves t).Nodup := nodup_of_le _ (by omega)
  induction gs using List.reverseRecOn generalizing t with
  | nil => exact ⟨t,v,h,nodup,by simpa using budget⟩
  | append_singleton pre g ih =>
    have hb : (leaves t).length+1+pre.length ≤ 8 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using budget
    by_cases ok : ∀ u ∈ leaves t, u ∈ pre.foldl step free
    · exact ih t v ok (by omega) (bound R lb pre t v ok) nodup
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ leaves t, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by simpa using h u hu
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let s := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vs : tv s = u := he.symm
      let z := rep u s t
      have vz : tv z = R := (rep_val t s u vs).trans v
      have cnt : (leaves t).count u = 1 := (List.nodup_iff_count_eq_one.mp nodup) _ hu
      have length := repl_len t s u
      have sl : (leaves s).length = 2 := rfl
      rw [cnt,sl] at length
      have small : (leaves z).length+pre.length ≤ 8 := by dsimp only [z]; omega
      have hz' : ∀ w ∈ leaves z, w ∈ pre.foldl step free := by
        intro w hw
        rcases repl_mem t s u w hw with ⟨hmem,ne⟩ | hs
        · have hw' : w ∈ step (pre.foldl step free) g := by simpa using h w hmem
          exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
        · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hs) with e|e
          · exact e ▸ ha
          · exact e ▸ hb'
      have c := bound R lb pre z vz hz'
      exact ih z vz hz' small c (nodup_of_le _ (by omega))
noncomputable def cert (s : Bool) (p : Cell) : Tr → Finset Tab := Tr.rec
  (fun a => {a}) (fun op a _ l r => if s = op then l ∪ r else if decide (p ∈ tv a) = s then l else r)
private lemma cert_sub (t : Tr) (s : Bool) (p : Cell) {u : Tab} (h : u ∈ cert s p t) : u ∈ leaves t := by
  induction t with
  | leaf a => simpa [cert,leaves] using h
  | node op a b ia ib =>
    change u ∈ leaves a ++ leaves b
    change u ∈ (if s = op then cert s p a ∪ cert s p b else if _ then cert s p a else cert s p b) at h
    split_ifs at h
    · exact List.mem_append.mpr ((Finset.mem_union.mp h).imp ia ib)
    · exact List.mem_append_left _ (ia h)
    · exact List.mem_append_right _ (ib h)

private lemma positive (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert true p t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      by_cases ha : p ∈ tv a
      · simpa only [cert,decide_eq_true ha,ite_true,Bool.true_eq_false,if_false] using ia ha (fun h => hn (Or.inl h))
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,Bool.true_eq_false,if_false] using ib (hp.resolve_left ha) (fun h => hn (Or.inr h))
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases hq : q ∈ tv a
      · obtain ⟨u,hu,h⟩ := ib hp.2 (fun h => hn ⟨hq,h⟩)
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ia hp.1 hq
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
private lemma negative (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert false q t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      rcases hp with hp|hp
      · obtain ⟨u,hu,h⟩ := ia hp (fun h => hn (Or.inl h))
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ib hp (fun h => hn (Or.inr h))
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬(q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases ha : q ∈ tv a
      · simpa only [cert,decide_eq_true ha,Bool.true_eq_false,Bool.false_eq_true,if_false] using ib hp.2 (fun h => hn ⟨ha,h⟩)
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,if_false,ite_true] using ia hp.1 ha

private lemma cross_unique (t : Tr) (p q : Cell) (distinct : (leaves t).Nodup) {u v : Tab}
    (up : u ∈ cert true p t) (un : u ∈ cert false q t)
    (vp : v ∈ cert true p t) (vn : v ∈ cert false q t) : u = v := by
  classical
  induction t with
  | leaf a => simpa [cert] using ((Finset.mem_singleton.mp up).trans (Finset.mem_singleton.mp vp).symm)
  | node op a b ia ib =>
    obtain ⟨da,db,dj⟩ := List.nodup_append'.mp distinct
    have dis (w : Tab) {s₁ s₂ : Bool} {p₁ p₂ : Cell} (l : w ∈ cert s₁ p₁ a) (r : w ∈ cert s₂ p₂ b) :
        False := dj (cert_sub _ _ _ l) (cert_sub _ _ _ r)
    have node_cert (s o : Bool) (z : Cell) : cert s z (.node o a b) =
        (if s = o then cert s z a ∪ cert s z b else if decide (z ∈ tv a) = s then cert s z a else cert s z b) := rfl
    cases op
    · simp only [node_cert,Bool.true_eq_false,if_false,if_true,Finset.mem_union,decide_eq_true_eq] at up un vp vn
      by_cases h : p ∈ tv a
      · rw [if_pos h] at up vp
        exact ia da up (un.resolve_right (dis u up)) vp (vn.resolve_right (dis v vp))
      · rw [if_neg h] at up vp
        exact ib db up (un.resolve_left (fun l => dis u l up)) vp (vn.resolve_left (fun l => dis v l vp))
    · simp only [node_cert,Bool.false_eq_true,if_false,if_true,Finset.mem_union,decide_eq_false_iff_not] at up un vp vn
      by_cases h : q ∉ tv a
      · rw [if_pos h] at un vn
        exact ia da (up.resolve_right (dis u un)) un (vp.resolve_right (dis v vn)) vn
      · rw [if_neg h] at un vn
        exact ib db (up.resolve_left (fun l => dis u l un)) un (vp.resolve_left (fun l => dis v l vn)) vn
abbrev M := Fin 32
def bit (m : M) (i : Fin 5) : Bool := m.val.testBit i.val
def den (ax : Bool) (m : M) : Tab := {p | bit m (if ax then p.2 else p.1) = true}
private lemma representSet (a : Set (Fin 5)) : ∃ m : M, ∀ i, bit m i = true ↔ i ∈ a := by
  classical
  have all : ∀ f : Fin 5 → Bool, ∃ m : M, ∀ i, bit m i = f i := by decide +kernel
  obtain ⟨m,hm⟩ := all (fun i => decide (i ∈ a))
  exact ⟨m, fun i => by simp [hm]⟩
def covers (P : Finset Tab) (A B : Finset M) :=
  ∀ u ∈ P, (∃ m ∈ A, u = den false m) ∨ (∃ m ∈ B, u = den true m)
private lemma get_families (P : Finset Tab) (f : ∀ u ∈ P, u ∈ free) :
    ∃ A B : Finset M, A.card+B.card ≤ P.card ∧ covers P A B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp [covers]⟩
  | @insert u P hu ih =>
    obtain ⟨A,B,hc,h⟩ := ih (fun w hw => f w (Finset.mem_insert_of_mem hw))
    rcases f u (Finset.mem_insert_self ..) with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den false m := by rw [ha]; ext x; exact (hm x.1).symm
      refine ⟨insert m A,B,?_,?_⟩
      · have hh := Finset.card_insert_le m A; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_left (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den true m := by rw [ha]; ext x; exact (hm x.2).symm
      refine ⟨A,insert m B,?_,?_⟩
      · have hh := Finset.card_insert_le m B; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_right (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)

def atCell (axis : Bool) (i k : Fin 5) : Cell := if axis then (k,i) else (i,k)
def table (n : Nat) (p : Cell) : Bool := n.testBit (5*p.1.val+p.2.val)
def clauses (n : Nat) (axis : Bool) : List (List M) := (List.finRange 5).flatMap fun i =>
  ((List.finRange 5).filter fun j => (List.finRange 5).any fun k =>
    table n (atCell axis i k) && !(table n (atCell axis j k))).map fun j =>
      (List.finRange 32).filter fun m => bit m i && !bit m j
def hits (A : Finset M) (cs : List (List M)) := ∀ c ∈ cs, ∃ m ∈ c, m ∈ A
private lemma forces_hits {P : Finset Tab} {A B : Finset M} {n : Nat}
    (h : covers P A B) (sep : separates P {p | table n p = true}) (axis : Bool) :
    hits (if axis then B else A) (clauses n axis) := by
  classical
  intro c hc
  simp only [clauses,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hc
  obtain ⟨i,j,⟨k,hpos,hneg⟩,rfl⟩ := hc
  have bad : ¬ (∀ u ∈ P, atCell axis i k ∈ u → atCell axis j k ∈ u) := by
    intro hh
    exact Bool.noConfusion (hneg.symm.trans (sep _ _ hh hpos))
  push_neg at bad
  obtain ⟨u,hu,h1,h2⟩ := bad
  rcases h _ hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩ <;> cases axis <;>
    simp_all [atCell,den] <;> exact ⟨m,by simp_all⟩

def missing (cs : List (List M)) (s : List M) : Option (List M) :=
  cs.find? (fun c => !(c.any fun x => s.contains x))
def accepted (can : List (List M)) (s : List M) : Bool :=
  can.any fun v => v.all fun x => s.contains x
def scan (cs can : List (List M)) : Nat → List M → Bool
  | 0,s => (missing cs s).isSome || accepted can s
  | d+1,s => (missing cs s).elim (accepted can s) (fun c => c.all fun x => scan cs can d (x::s))
private lemma found {cs : List (List M)} {v : List M} {seen : List M}
    (h : missing cs seen = some v) : v ∈ cs ∧ ∀ x ∈ v, x ∉ seen := by
  have hp := List.find?_some (by exact h : cs.find? _ = some v)
  exact ⟨List.mem_of_find?_eq_some h,by simpa using hp⟩
private lemma finish_scan {can : List (List M)} {seen : List M} {A : Finset M} (hs : ∀ x ∈ seen, x ∈ A)
    (ok : accepted can seen = true) : ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp ok
  exact ⟨v,hv,fun x hx => hs x (by simpa using List.all_eq_true.mp hh x hx)⟩
private lemma completeness (cs can : List (List M)) (A : Finset M) (hit : hits A cs)
    (d : Nat) (seen : List M) (hs : ∀ x ∈ seen, x ∈ A)
    (bound : A.card ≤ seen.toFinset.card+d) (ok : scan cs can d seen = true) :
    ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  classical
  induction d generalizing seen with
  | zero =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have sub : seen.toFinset ⊆ A := fun x hx => hs x (List.mem_toFinset.mp hx)
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have : x ∈ seen.toFinset := eq ▸ ha
      exact (hn x hx (by simpa using this)).elim
  | succ d ih =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have xn : x ∉ seen.toFinset := by simpa using hn x hx
      have hscan : c.all (fun x => scan cs can d (x::seen)) = true := by simpa [scan,e] using ok
      apply ih (x::seen) _ _ (List.all_eq_true.mp hscan x hx)
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · exact hs y hy
      · simp only [List.toFinset_cons,Finset.card_insert_of_notMem xn]; omega

def allFour (can : List (List M)) : Bool := can.all fun v => decide (v.toFinset.card = 4)
private lemma pick_small {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) (ha : A.card ≤ 4) :
    ∃ v ∈ can, v.toFinset = A ∧ A.card = 4 := by
  obtain ⟨v,hv,sub⟩ := completeness cs can A hit 4 [] (by simp) (by simpa using ha) hs
  have h4 : v.toFinset.card = 4 := of_decide_eq_true (List.all_eq_true.mp hf v hv)
  have hsub : v.toFinset ⊆ A := fun x hx => sub x (List.mem_toFinset.mp hx)
  have e := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨v,hv,e,e ▸ h4⟩
private lemma min_four {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) : 4 ≤ A.card := by
  by_contra! h
  obtain ⟨_,_,_,e⟩ := pick_small hit hs hf (by omega)
  omega
def pt (x : Nat) : Cell := (Fin.ofNat 5 ((x % 25) / 5), Fin.ofNat 5 x)
def onlySep (v : List M) (i j : Fin 5) (m : M) : Bool :=
  v.all fun a => !(bit a i && !bit a j) || a == m
private lemma only_mem {v : List M} {i j : Fin 5} {m a : M} (h : onlySep v i j m = true)
    (ha : a ∈ v.toFinset) (hi : bit a i = true) (hj : ¬ bit a j = true) : a = m := by
  have := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
  simpa [hi,Bool.eq_false_iff.mpr hj] using this
private lemma row_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep r i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (i,k) ∈ u) (hj : (j,k) ∉ u) : u = den false m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · rw [only_mem hs ha hi hj]
  · exact False.elim (hj hi)
private lemma col_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep c i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (k,i) ∈ u) (hj : (k,j) ∉ u) : u = den true m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact False.elim (hj hi)
  · rw [only_mem hs ha hi hj]

def validAt (n : Nat) (r c : List M) (p q : Cell) (rp rn cp cn : Fin 5) (m k : M) : Bool :=
  table n p && (!table n q && (!table n (rp,p.2) && (table n (rn,q.2) &&
  (!table n (p.1,cp) && (table n (q.1,cn) && (onlySep r p.1 rp m &&
  (onlySep r rn q.1 m && (onlySep c p.2 cp k && onlySep c cn q.2 k))))))))
def valid (n : Nat) (r c : List M) (x : Nat) : Bool :=
  validAt n r c (pt x) (pt (x/25)) (Fin.ofNat 5 (x/625)) (Fin.ofNat 5 (x/3125))
    (Fin.ofNat 5 (x/15625)) (Fin.ofNat 5 (x/78125)) (Fin.ofNat 32 (x/390625)) (Fin.ofNat 32 (x/12500000))
private lemma impossible_at {n : Nat} {r c : List M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset c.toFinset)
    {p q : Cell} {rp rn cp cn : Fin 5} {m k : M}
    (ok : validAt n r c p q rp rn cp cn m k = true) : False := by
  classical
  simp only [validAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pc,nc,spr,snr,spc,snc⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (rp,p.2) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (rn,q.2) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (p.1,cp) (po _ pp) (ne _ pc)
  obtain ⟨z,hz,zp,zb⟩ := negative t (q.1,cn) q (po _ nc) (ne _ nn)
  have ueq := row_force h spr (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := row_force h snr (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := col_force h spc (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := col_force h snc (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [uy,yeq] at up ub
  exact ub up

def zipOK (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && zipOK f as bs
  | _,_ => false
private lemma zip_sound {f : α → β → Bool} {xs : List α} {ys : List β} (h : zipOK f xs ys = true) :
    ∀ a ∈ xs, ∃ b ∈ ys, f a b = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hh : f x y = true ∧ zipOK f xs ys = true := by simpa only [zipOK,Bool.and_eq_true] using h
      obtain ⟨hf,ht⟩ := hh
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact ⟨y,List.mem_cons_self ..,hf⟩
      · obtain ⟨b,hb,hf⟩ := ih ht a h'
        exact ⟨b,List.mem_cons_of_mem _ hb,hf⟩
def gridOK (n : Nat) (rows cols : List (List M)) (grid : List (List Nat)) :=
  zipOK (fun r g => zipOK (valid n r) cols g) rows grid

private theorem lb_of (n : Nat) (rows cols : List (List M))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) :
    ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P {p | table n p = true} → 8 ≤ P.card := by
  intro P F S
  obtain ⟨A,B,hc,h⟩ := get_families P F
  have aa := min_four (forces_hits h S false) sr fr
  have bb := min_four (forces_hits h S true) sc fc
  change 4 ≤ A.card at aa
  change 4 ≤ B.card at bb
  omega

private theorem readonce8_of (n : Nat) (rows cols : List (List M)) (grid : List (List Nat))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) (ok : gridOK n rows cols grid = true)
    (t : Tr) (v : tv t = {p | table n p = true}) (f : ∀ u ∈ leaves t, u ∈ free)
    (nd : (leaves t).Nodup) (sz : (leaves t).length ≤ 8) : False := by
  classical
  let P := (leaves t).toFinset
  obtain ⟨A,B,hc,h⟩ := get_families P (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates P {p | table n p = true} :=
    fun p q h => v ▸ leaf_mono t p q (fun u hu => h u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses n false) := forces_hits h hs false
  have ac : hits B (clauses n true) := forces_hits h hs true
  have aa := min_four ar sr fr
  have bb := min_four ac sc fc
  have pc : P.card ≤ (leaves t).length := List.toFinset_card_le _
  obtain ⟨r,hr,er,_⟩ := pick_small ar sr fr (by omega)
  obtain ⟨c,hc',ec,_⟩ := pick_small ac sc fc (by omega)
  obtain ⟨g,_,hg⟩ := zip_sound ok r hr
  obtain ⟨x,_,hx⟩ := zip_sound hg c hc'
  rw [← er,← ec] at h
  exact impossible_at v nd h hx

private lemma fold_snoc (pre : List G) (g : G) (A : Set Tab) :
    (pre ++ [g]).foldl step A = step (pre.foldl step A) g := by simp

private lemma boundL (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (D : List Tab) (hD : ∀ u ∈ D, u ∈ gs.foldl step free)
    (sep : ∀ p q : Cell, (∀ u ∈ D, p ∈ u → q ∈ u) → p ∈ R → q ∈ R) :
    8 ≤ D.toFinset.card + gs.length := by
  classical
  obtain ⟨P,hP,hc,run⟩ := extract gs free D.toFinset (by simpa using hD)
  apply le_trans (lb P hP _) hc
  intro p q hp
  apply sep p q
  intro u hu
  apply inherits gs (A := ↑P) hp u
  exact run _ (fun _ ht => ht) u (List.mem_toFinset.mpr hu)

private lemma sepB {R H : Tab} {t s : Tr} {L : List Tab} (v : tv t = R) (vs : tv s = H)
    (perm : (leaves t).Perm (H :: H :: L)) :
    ∀ p q : Cell, (∀ u ∈ L ++ leaves s, p ∈ u → q ∈ u) → p ∈ R → q ∈ R := by
  intro p q hpq
  have hH : p ∈ H → q ∈ H := by
    rw [← vs]
    exact leaf_mono s p q (fun w hw => hpq w (List.mem_append_right _ hw))
  rw [← v]
  apply leaf_mono t p q
  intro u hu
  have hu' := perm.subset hu
  simp only [List.mem_cons] at hu'
  rcases hu' with e | e | hu'
  · rw [e]; exact hH
  · rw [e]; exact hH
  · exact hpq u (List.mem_append_left _ hu')

noncomputable def fsub (u : Tab) (w : List Tab) (a : Tab) : List Tab := if a = u then w else [a]

private lemma leaves_rep (t s : Tr) (u : Tab) :
    leaves (rep u s t) = (leaves t).flatMap (fsub u (leaves s)) := by
  induction t with
  | leaf a =>
    show leaves (if a = u then s else Tr.leaf a) = [a].flatMap (fsub u (leaves s))
    by_cases e : a = u <;> simp [e, fsub, leaves]
  | node op a b ia ib =>
    show leaves (rep u s a) ++ leaves (rep u s b) = (leaves a ++ leaves b).flatMap (fsub u (leaves s))
    rw [List.flatMap_append, ia, ib]

private lemma flat_len (l w : List Tab) (u : Tab) :
    (l.flatMap (fsub u w)).length + l.count u = l.length + l.count u * w.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : a = u
    · subst e
      simp only [List.flatMap_cons, fsub, if_true, List.length_append, List.count_cons_self,
        List.length_cons]
      nlinarith [ih]
    · have ne : (a == u) = false := by simpa using e
      have h1 : (List.flatMap (fsub u w) (a :: l)).length = (List.flatMap (fsub u w) l).length + 1 := by
        rw [List.flatMap_cons, fsub, if_neg e, List.length_append, List.length_singleton, Nat.add_comm]
      have h2 : (a :: l).count u = l.count u := by simp [List.count_cons, ne]
      rw [h1, h2, List.length_cons]
      omega

private lemma flat_mem {l w : List Tab} {u v : Tab} (h : v ∈ l.flatMap (fsub u w)) :
    (v ∈ l ∧ v ≠ u) ∨ v ∈ w := by
  obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp h
  by_cases e : a = u
  · rw [fsub, if_pos e] at hv; exact Or.inr hv
  · rw [fsub, if_neg e] at hv
    have : v = a := List.mem_singleton.mp hv
    subst this; exact Or.inl ⟨ha, e⟩

private lemma split2 (l : List Tab) (u : Tab) (hc : 2 ≤ l.count u)
    (hb : l.length ≤ l.toFinset.card + 1) :
    ∃ L : List Tab, l.Perm (u :: u :: L) ∧ u ∉ L ∧ L.Nodup := by
  classical
  have m1 : u ∈ l := List.count_pos_iff.mp (by omega)
  have m2 : u ∈ l.erase u := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have p : l.Perm (u :: u :: (l.erase u).erase u) :=
    (List.perm_cons_erase m1).trans (List.Perm.cons u (List.perm_cons_erase m2))
  refine ⟨(l.erase u).erase u, p, ?_⟩
  have len := p.length_eq
  simp only [List.length_cons] at len
  have e1 : l.toFinset = insert u ((l.erase u).erase u).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ p]; simp
  have cl := List.toFinset_card_le ((l.erase u).erase u)
  have uL : u ∉ (l.erase u).erase u := by
    intro hm
    rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm)] at e1
    rw [e1] at hb
    omega
  refine ⟨uL, nodup_of_le _ ?_⟩
  rw [e1, Finset.card_insert_of_notMem (by simpa using uL)] at hb
  omega

private theorem flattenB (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) :
    ∀ (t s : Tr) (H : Tab) (L : List Tab), tv t = R → tv s = H → (leaves t).Perm (H :: H :: L) →
      H ∉ gs.foldl step free → (∀ u ∈ L ++ leaves s, u ∈ gs.foldl step free) →
      (L ++ leaves s).length + gs.length ≤ 8 →
    ∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8 := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro t s H L v vs perm hH hin budget
    have hb := boundL R lb [] (L ++ leaves s) hin (sepB v vs perm)
    refine ⟨t, s, H, L, v, vs, perm, ?_, hin, nodup_of_le _ (by omega), by omega⟩
    intro hL; exact hH (hin H (List.mem_append_left _ hL))
  | append_singleton pre g ih =>
    intro t s H L v vs perm hH hin budget
    have len : (pre ++ [g]).length = pre.length + 1 := by simp
    have hH' : H ∉ pre.foldl step free := fun h => hH (by rw [fold_snoc]; exact Or.inl h)
    have hb := boundL R lb (pre ++ [g]) (L ++ leaves s) hin (sepB v vs perm)
    have nd : (L ++ leaves s).Nodup := nodup_of_le _ (by omega)
    by_cases ok : ∀ u ∈ L ++ leaves s, u ∈ pre.foldl step free
    · exact ih t s H L v vs perm hH' ok (by omega)
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ L ++ leaves s, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by have := hin u hu; rwa [fold_snoc] at this
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let sg := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vsg : tv sg = u := he.symm
      have uH : H ≠ u := fun e => hH (e ▸ hin u hu)
      have fH : fsub u (leaves sg) H = [H] := if_neg uH
      refine ih (rep u sg t) (rep u sg s) H (L.flatMap (fsub u (leaves sg)))
        ((rep_val t sg u vsg).trans v) ((rep_val s sg u vsg).trans vs) ?_ hH' ?_ ?_
      · rw [leaves_rep]
        have e2 : (H :: H :: L).flatMap (fsub u (leaves sg)) =
            H :: H :: L.flatMap (fsub u (leaves sg)) := by
          simp only [List.flatMap_cons, fH, List.singleton_append]
        exact e2 ▸ perm.flatMap_right _
      · intro w hw
        rw [leaves_rep, ← List.flatMap_append] at hw
        rcases flat_mem hw with ⟨hmem,ne⟩ | hs
        · have hw' : w ∈ step (pre.foldl step free) g := by have := hin w hmem; rwa [fold_snoc] at this
          exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
        · rcases (show w = g.1 ∨ w = g.2.1 by simpa [sg,leaves] using hs) with e|e
          · exact e ▸ ha
          · exact e ▸ hb'
      · rw [leaves_rep, ← List.flatMap_append]
        have cnt : (L ++ leaves s).count u = 1 := (List.nodup_iff_count_eq_one.mp nd) _ hu
        have hl := flat_len (L ++ leaves s) (leaves sg) u
        have sl : (leaves sg).length = 2 := rfl
        rw [cnt, sl] at hl
        omega

private theorem flattenA (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) :
    ∀ t : Tr, tv t = R → (∀ u ∈ leaves t, u ∈ gs.foldl step free) → (leaves t).length + gs.length ≤ 9 →
    (∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 9) ∨
    (∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro t v h budget
    have hc := bound R lb [] t v h
    by_cases nd : (leaves t).Nodup
    · exact Or.inl ⟨t, v, h, nd, by simpa using budget⟩
    · right
      obtain ⟨u, hu⟩ : ∃ u, 2 ≤ (leaves t).count u := by
        by_contra hne
        push_neg at hne
        exact nd (List.nodup_iff_count_le_one.mpr (fun a => by have := hne a; omega))
      obtain ⟨L, perm, uL, Lnd⟩ := split2 (leaves t) u hu (by omega)
      have umem : u ∈ leaves t := List.count_pos_iff.mp (by omega)
      have e := perm.length_eq
      simp only [List.length_cons] at e
      refine ⟨t, .leaf u, u, L, v, rfl, perm, uL, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact h w (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
        · have : w = u := by simpa [leaves] using hw
          exact this ▸ h u umem
      · show (L ++ [u]).Nodup
        exact (List.perm_append_singleton u L).nodup_iff.mpr (List.nodup_cons.mpr ⟨uL, Lnd⟩)
      · show (L ++ [u]).length ≤ 8
        simp only [List.length_append, List.length_singleton]
        omega
  | append_singleton pre g ih =>
    intro t v h budget
    have len : (pre ++ [g]).length = pre.length + 1 := by simp
    by_cases ok : ∀ u ∈ leaves t, u ∈ pre.foldl step free
    · exact ih t v ok (by omega)
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ leaves t, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by have := h u hu; rwa [fold_snoc] at this
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let s := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vs : tv s = u := he.symm
      have hc := bound R lb (pre ++ [g]) t v h
      have sl : (leaves s).length = 2 := rfl
      by_cases c1 : (leaves t).count u ≤ 1
      · have cnt : (leaves t).count u = 1 := by have := List.count_pos_iff.mpr hu; omega
        let z := rep u s t
        have vz : tv z = R := (rep_val t s u vs).trans v
        have length := repl_len t s u
        rw [cnt,sl] at length
        have hz' : ∀ w ∈ leaves z, w ∈ pre.foldl step free := by
          intro w hw
          rcases repl_mem t s u w hw with ⟨hmem,ne⟩ | hs
          · have hw' : w ∈ step (pre.foldl step free) g := by have := h w hmem; rwa [fold_snoc] at this
            exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
          · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hs) with e|e
            · exact e ▸ ha
            · exact e ▸ hb'
        exact ih z vz hz' (by dsimp only [z]; omega)
      · right
        obtain ⟨L, perm, uL, Lnd⟩ := split2 (leaves t) u (by omega) (by omega)
        have e := perm.length_eq
        simp only [List.length_cons] at e
        apply flattenB R lb pre t s u L v vs perm hn
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · have hmem : w ∈ leaves t :=
              perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
            have hw' : w ∈ step (pre.foldl step free) g := by have := h w hmem; rwa [fold_snoc] at this
            refine hw'.resolve_right (fun h' => uL ?_)
            have e1 : w = u := h'.2.2.trans he.symm
            rw [← e1]; exact hw
          · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hw) with e|e
            · exact e ▸ ha
            · exact e ▸ hb'
        · rw [List.length_append, sl]; omega

private theorem reduce (R : Tab)
    (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (budget : gs.length ≤ 8) (out : R ∈ gs.foldl step free) :
    (∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 9) ∨
    (∃ (t s : Tr) (H : Tab) (L : List Tab), tv t = R ∧ tv s = H ∧ (leaves t).Perm (H :: H :: L) ∧
      H ∉ L ∧ (∀ u ∈ L ++ leaves s, u ∈ free) ∧ (L ++ leaves s).Nodup ∧
      (L ++ leaves s).length ≤ 8) :=
  flattenA R lb gs (.leaf R) rfl (by simpa [leaves] using out) (by change 1 + gs.length ≤ 9; omega)

private lemma den_inj : ∀ m1 m2 : M, (∀ i : Fin 5, bit m1 i = bit m2 i) → m1 = m2 := by
  decide +kernel

private lemma den_eq_row {m1 m2 : M} (e : den false m1 = den false m2) : m1 = m2 := by
  apply den_inj
  intro i
  have h := congrArg (fun S : Tab => (i, (0 : Fin 5)) ∈ S) e
  simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false] at h
  exact Bool.eq_iff_iff.mpr (by simpa using h)

private lemma den_eq_col {m1 m2 : M} (e : den true m1 = den true m2) : m1 = m2 := by
  apply den_inj
  intro i
  have h := congrArg (fun S : Tab => ((0 : Fin 5), i) ∈ S) e
  simp only [den, Set.mem_setOf_eq, if_true] at h
  exact Bool.eq_iff_iff.mpr (by simpa using h)

private lemma row_force' {P : Finset Tab} {r : List M} {B : Finset M} (h : covers P r.toFinset B)
    {i j k : Fin 5} {m : M} (hs : onlySep r i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (i,k) ∈ u) (hj : (j,k) ∉ u) : u = den false m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · rw [only_mem hs ha hi hj]
  · exact False.elim (hj hi)

private lemma col_force' {P : Finset Tab} {c : List M} {A : Finset M} (h : covers P A c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep c i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (k,i) ∈ u) (hj : (k,j) ∉ u) : u = den true m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact False.elim (hj hi)
  · rw [only_mem hs ha hi hj]

def validRAt (n : Nat) (r : List M) (p q : Cell) (rp rn rp2 rn2 : Fin 5) (m1 m2 : M) : Bool :=
  table n p && (!table n q && (!table n (rp,p.2) && (table n (rn,q.2) &&
  (!table n (rp2,p.2) && (table n (rn2,q.2) && (onlySep r p.1 rp m1 && (onlySep r rn q.1 m1 &&
  (onlySep r p.1 rp2 m2 && (onlySep r rn2 q.1 m2 && !(m1 == m2))))))))))

def validCAt (n : Nat) (c : List M) (p q : Cell) (cp cn cp2 cn2 : Fin 5) (k1 k2 : M) : Bool :=
  table n p && (!table n q && (!table n (p.1,cp) && (table n (q.1,cn) &&
  (!table n (p.1,cp2) && (table n (q.1,cn2) && (onlySep c p.2 cp k1 && (onlySep c cn q.2 k1 &&
  (onlySep c p.2 cp2 k2 && (onlySep c cn2 q.2 k2 && !(k1 == k2))))))))))

def validR (n : Nat) (r : List M) : List Nat → Bool
  | [a,b,c,d,e,f,g,h,i,j] => validRAt n r (Fin.ofNat 5 a, Fin.ofNat 5 b) (Fin.ofNat 5 c, Fin.ofNat 5 d)
      (Fin.ofNat 5 e) (Fin.ofNat 5 f) (Fin.ofNat 5 g) (Fin.ofNat 5 h) (Fin.ofNat 32 i) (Fin.ofNat 32 j)
  | _ => false

def validC (n : Nat) (c : List M) : List Nat → Bool
  | [a,b,c',d,e,f,g,h,i,j] => validCAt n c (Fin.ofNat 5 a, Fin.ofNat 5 b) (Fin.ofNat 5 c', Fin.ofNat 5 d)
      (Fin.ofNat 5 e) (Fin.ofNat 5 f) (Fin.ofNat 5 g) (Fin.ofNat 5 h) (Fin.ofNat 32 i) (Fin.ofNat 32 j)
  | _ => false

private lemma impossible_rows {n : Nat} {r : List M} {B : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset B)
    {p q : Cell} {rp rn rp2 rn2 : Fin 5} {m1 m2 : M}
    (ok : validRAt n r p q rp rn rp2 rn2 m1 m2 = true) : False := by
  classical
  simp only [validRAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pr2,nr2,s1,s2,s3,s4,hne⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (rp,p.2) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (rn,q.2) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (rp2,p.2) (po _ pp) (ne _ pr2)
  obtain ⟨z,hz,zp,zb⟩ := negative t (rn2,q.2) q (po _ nr2) (ne _ nn)
  have ueq := row_force' h s1 (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := row_force' h s2 (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := row_force' h s3 (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := row_force' h s4 (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [ueq, yeq] at uy
  have e := den_eq_row uy
  rw [e] at hne
  simp at hne

private lemma impossible_cols {n : Nat} {c : List M} {A : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset A c.toFinset)
    {p q : Cell} {cp cn cp2 cn2 : Fin 5} {k1 k2 : M}
    (ok : validCAt n c p q cp cn cp2 cn2 k1 k2 = true) : False := by
  classical
  simp only [validCAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pr2,nr2,s1,s2,s3,s4,hne⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (p.1,cp) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (q.1,cn) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (p.1,cp2) (po _ pp) (ne _ pr2)
  obtain ⟨z,hz,zp,zb⟩ := negative t (q.1,cn2) q (po _ nr2) (ne _ nn)
  have ueq := col_force' h s1 (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := col_force' h s2 (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := col_force' h s3 (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := col_force' h s4 (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [ueq, yeq] at uy
  have e := den_eq_col uy
  rw [e] at hne
  simp at hne

private lemma validR_sound {n : Nat} {r : List M} {B : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset B) {w : List Nat} (ok : validR n r w = true) : False := by
  match w, ok with
  | [_,_,_,_,_,_,_,_,_,_], ok => exact impossible_rows v nd h ok

private lemma validC_sound {n : Nat} {c : List M} {A : Finset M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset A c.toFinset) {w : List Nat} (ok : validC n c w = true) : False := by
  match w, ok with
  | [_,_,_,_,_,_,_,_,_,_], ok => exact impossible_cols v nd h ok

theorem cross_unique1 (t : Tr) (p q : Cell) {u v : Tab}
    (cu : (leaves t).count u = 1) (cv : (leaves t).count v = 1)
    (up : u ∈ cert true p t) (un : u ∈ cert false q t)
    (vp : v ∈ cert true p t) (vn : v ∈ cert false q t) : u = v := by
  classical
  induction t with
  | leaf a => simpa [cert] using ((Finset.mem_singleton.mp up).trans (Finset.mem_singleton.mp vp).symm)
  | node op a b ia ib =>
    have cnt (w : Tab) : (leaves (Tr.node op a b)).count w = (leaves a).count w + (leaves b).count w :=
      List.count_append
    have one (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ s₂ : Bool} {p₁ p₂ : Cell}
        (l : w ∈ cert s₁ p₁ a) (r : w ∈ cert s₂ p₂ b) : False := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      have h2 := List.count_pos_iff.mpr (cert_sub _ _ _ r)
      rw [cnt] at hw; omega
    have ca (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ : Bool} {p₁ : Cell}
        (l : w ∈ cert s₁ p₁ a) : (leaves a).count w = 1 := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      rw [cnt] at hw; omega
    have cb (w : Tab) (hw : (leaves (Tr.node op a b)).count w = 1) {s₁ : Bool} {p₁ : Cell}
        (l : w ∈ cert s₁ p₁ b) : (leaves b).count w = 1 := by
      have h1 := List.count_pos_iff.mpr (cert_sub _ _ _ l)
      rw [cnt] at hw; omega
    have node_cert (s o : Bool) (z : Cell) : cert s z (.node o a b) =
        (if s = o then cert s z a ∪ cert s z b else if decide (z ∈ tv a) = s then cert s z a else cert s z b) := rfl
    cases op
    · simp only [node_cert,Bool.true_eq_false,if_false,if_true,Finset.mem_union,decide_eq_true_eq] at up un vp vn
      by_cases h : p ∈ tv a
      · rw [if_pos h] at up vp
        exact ia (ca u cu up) (ca v cv vp) up (un.resolve_right (one u cu up))
          vp (vn.resolve_right (one v cv vp))
      · rw [if_neg h] at up vp
        exact ib (cb u cu up) (cb v cv vp) up (un.resolve_left (fun l => one u cu l up))
          vp (vn.resolve_left (fun l => one v cv l vp))
    · simp only [node_cert,Bool.false_eq_true,if_false,if_true,Finset.mem_union,decide_eq_false_iff_not] at up un vp vn
      by_cases h : q ∉ tv a
      · rw [if_pos h] at un vn
        exact ia (ca u cu un) (ca v cv vn) (up.resolve_right (one u cu un)) un
          (vp.resolve_right (one v cv vn)) vn
      · rw [if_neg h] at un vn
        exact ib (cb u cu un) (cb v cv vn) (up.resolve_left (fun l => one u cu l un)) un
          (vp.resolve_left (fun l => one v cv l vn)) vn

theorem shared_unfold (t s : Tr) (H : Tab) (L : List Tab) (R : Tab) (v : tv t = R)
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup) :
    tv (rep H s t) = R ∧ (∀ u ∈ leaves (rep H s t), u ∈ free) ∧
      (leaves (rep H s t)).Perm (leaves s ++ leaves s ++ L) ∧
      ∀ u ∈ L, (leaves (rep H s t)).count u = 1 := by
  classical
  have fL : L.flatMap (fsub H (leaves s)) = L := by
    have : ∀ l : List Tab, H ∉ l → l.flatMap (fsub H (leaves s)) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hl
        have ha : a ≠ H := fun e => hl (e ▸ List.mem_cons_self ..)
        rw [List.flatMap_cons, fsub, if_neg ha, ih (fun h => hl (List.mem_cons_of_mem _ h))]
        rfl
    exact this L hL
  have pm : (leaves (rep H s t)).Perm (leaves s ++ leaves s ++ L) := by
    rw [leaves_rep]
    have e2 : (H :: H :: L).flatMap (fsub H (leaves s)) = leaves s ++ leaves s ++ L := by
      simp only [List.flatMap_cons, fsub, if_true, fL, List.append_assoc]
    exact e2 ▸ perm.flatMap_right _
  refine ⟨(rep_val t s H vs).trans v, ?_, pm, ?_⟩
  · intro u hu
    have hu' := pm.subset hu
    simp only [List.mem_append] at hu'
    rcases hu' with (h | h) | h
    · exact f u (List.mem_append_right _ h)
    · exact f u (List.mem_append_right _ h)
    · exact f u (List.mem_append_left _ h)
  · intro u hu
    have c1 := (List.nodup_iff_count_eq_one.mp nd) u (List.mem_append_left _ hu)
    rw [pm.count_eq, List.count_append, List.count_append]
    rw [List.count_append] at c1
    have hs : u ∉ leaves s := fun h => (List.disjoint_of_nodup_append nd) hu h
    rw [List.count_eq_zero_of_not_mem hs] at c1 ⊢
    omega

private def rowsGood : List (List M) :=
[[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,14,18,25],
[5,14,19,24],
[6,9,19,28],
[6,11,17,28],
[6,11,21,24],
[6,13,17,26],
[6,13,19,24],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[9,14,18,20],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[10,13,19,20],
[10,13,22,25],
[11,12,17,22],
[11,12,18,21],
[11,12,22,25],
[11,13,22,24]]

def rowsBad : List (List M) :=
[[6,9,18,28],
[6,9,20,26],
[6,9,21,26]]

private def colsGood : List (List M) :=
[[3,9,14,20],
[3,12,21,26],
[3,12,22,25],
[3,13,20,26],
[3,13,22,24],
[3,14,20,25],
[3,14,21,24],
[5,10,19,28],
[5,10,22,25],
[5,11,18,28],
[5,11,22,24],
[5,11,22,28],
[5,14,18,25],
[5,14,19,24],
[6,9,19,28],
[6,9,21,26],
[6,11,17,28],
[6,11,21,24],
[6,11,21,28],
[6,13,17,26],
[6,13,19,24],
[7,9,18,28],
[7,9,20,26],
[7,10,17,28],
[7,10,20,25],
[7,12,17,26],
[7,12,18,25],
[9,14,18,21],
[9,14,19,20],
[10,13,17,22],
[11,12,17,22],
[11,12,18,21],
[11,12,21,22]]

def colsBad : List (List M) :=
[[3,10,13,20],
[7,9,10,20],
[10,13,19,20]]

private def rows : List (List M) := rowsGood ++ rowsBad

private def cols : List (List M) := colsGood ++ colsBad

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fr : allFour rows = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem fc : allFour cols = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sr : scan (clauses 21407937 false) rows 4 [] = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 120000 in
private theorem sc : scan (clauses 21407937 true) cols 4 [] = true := by decide +kernel

theorem lb69 : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P {p | table 21407937 p = true} →
    8 ≤ P.card :=
  lb_of 21407937 rows cols sr sc fr fc

def cs (S : Nat) : Tab := {p | S.testBit (5*p.1.val+p.2.val) = true}

def LB (P Q k : Nat) : Prop :=
  ∀ z : Tr, (∀ u ∈ leaves z, u ∈ free) → cs P ⊆ tv z → (∀ q ∈ cs Q, q ∉ tv z) → k ≤ (leaves z).length

def pairMask (f : Fin 5 → Fin 5 → Bool) : Nat :=
  (List.finRange 25).foldl
    (fun acc b => if f (Fin.ofNat 5 (b.val / 5)) (Fin.ofNat 5 b.val) then acc ||| 2 ^ b.val else acc) 0

def relRow (P Q : Nat) : Nat := pairMask fun i i' =>
  (List.finRange 5).any fun j => P.testBit (5*i.val+j.val) && Q.testBit (5*i'.val+j.val)

def relCol (P Q : Nat) : Nat := pairMask fun j j' =>
  (List.finRange 5).any fun i => P.testBit (5*i.val+j.val) && Q.testBit (5*i.val+j'.val)

def coverMask (m : M) : Nat := pairMask fun i i' => bit m i && !bit m i'
def firstPair (R : Nat) : Option (Fin 5 × Fin 5) :=
  ((List.finRange 5).flatMap fun i => (List.finRange 5).map fun i' => (i,i')).find?
    fun x => R.testBit (5*x.1.val+x.2.val)

def noCover : Nat → Nat → Bool
  | 0, R => (firstPair R).isSome
  | d+1, R => match firstPair R with
    | none => false
    | some x => (List.finRange 32).all fun m =>
        !(bit m x.1 && !bit m x.2) || noCover d (R - (R &&& coverMask m))
def rhoLB (R : Nat) : Nat := (List.range 4).foldl (fun acc d => if noCover d R then d+1 else acc) 0
def rk (P Q : Nat) : Nat := rhoLB (relRow P Q) + rhoLB (relCol P Q)

theorem cs_T : cs 21407937 = {p | table 21407937 p = true} := rfl

theorem snd_cs_compl (T : Nat) (hT : T < 2 ^ 25) (p : Cell) :
    p ∈ cs (2 ^ 25 - (T + 1)) ↔ p ∉ cs T := by
  simp only [cs, Set.mem_setOf_eq]
  rw [Nat.testBit_two_pow_sub_succ hT]
  have h25 : 5*p.1.val+p.2.val < 25 := by omega
  simp [h25]
theorem cs_Tc (p : Cell) : p ∈ cs 12146494 ↔ p ∉ cs 21407937 := by
  have e : (12146494 : Nat) = 2 ^ 25 - (21407937 + 1) := by norm_num
  rw [e]
  exact snd_cs_compl 21407937 (by norm_num) p
theorem LB_mono {P Q P' Q' k : Nat} (h : LB P Q k) (hP : cs P ⊆ cs P') (hQ : cs Q ⊆ cs Q') :
    LB P' Q' k := by
  intro z fz hP' hQ'
  exact h z fz (hP.trans hP') (fun q hq => hQ' q (hQ hq))

theorem snd_fold_bit (g : Fin 25 → Bool) (n : Nat) : ∀ (l : List (Fin 25)) (acc : Nat),
    (l.foldl (fun acc b => if g b then acc ||| 2 ^ b.val else acc) acc).testBit n =
      (acc.testBit n || l.any (fun b => decide (b.val = n) && g b))
  | [], acc => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, snd_fold_bit g n l, List.any_cons]
    by_cases hb : g b = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true, Bool.or_assoc]
    · simp only [hb, Bool.false_eq_true, if_false, Bool.and_false, Bool.false_or]
theorem pairMask_spec (f : Fin 5 → Fin 5 → Bool) (i i' : Fin 5) :
    (pairMask f).testBit (5*i.val+i'.val) = f i i' := by
  have h25 : 5*i.val+i'.val < 25 := by omega
  unfold pairMask
  rw [snd_fold_bit (fun b => f (Fin.ofNat 5 (b.val / 5)) (Fin.ofNat 5 b.val)) _ (List.finRange 25) 0]
  have e1 : (Fin.ofNat 5 ((5*i.val+i'.val) / 5) : Fin 5) = i := by
    apply Fin.ext; simp only [Fin.val_ofNat]; omega
  have e2 : (Fin.ofNat 5 (5*i.val+i'.val) : Fin 5) = i' := by
    apply Fin.ext; simp only [Fin.val_ofNat]; omega
  rw [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, -, hb⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb1, hb2⟩ := hb
    rw [hb1, e1, e2] at hb2
    exact hb2
  · intro hf
    refine ⟨⟨5*i.val+i'.val, h25⟩, List.mem_finRange _, ?_⟩
    simp only [decide_true, Bool.true_and]
    rw [e1, e2]
    exact hf
theorem snd_sub_bit : ∀ (a b : Nat), b &&& a = b → ∀ i, (a - b).testBit i = (a.testBit i && !b.testBit i) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hb i
    have hb0 : b.testBit 0 = true → a.testBit 0 = true := by
      intro h
      have := congrArg (fun x => x.testBit 0) hb
      simp only [Nat.testBit_and] at this
      rw [h] at this
      simpa using this
    have hhalf : b / 2 &&& a / 2 = b / 2 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have : (b &&& a).testBit (j+1) = b.testBit (j+1) := congrArg (fun x => x.testBit (j+1)) hb
      rw [Nat.testBit_and] at this
      simp only [Nat.testBit_succ] at this
      rw [Nat.testBit_and]
      exact this
    have hle2 : b / 2 ≤ a / 2 := by
      rw [← hhalf]; exact Nat.and_le_right
    have hmod : b % 2 ≤ a % 2 := by
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · omega
      · have h1 : b.testBit 0 = true := by simp [Nat.testBit_zero, h]
        have h2 := hb0 h1
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h2
        omega
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have : (a - b) % 2 = a % 2 - b % 2 := by omega
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h']
    | succ j =>
      simp only [Nat.testBit_succ]
      have : (a - b) / 2 = a / 2 - b / 2 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        simp
      · exact ih (a / 2) (by omega) (b / 2) hhalf j
theorem snd_diff_bit (R C n : Nat) :
    (R - (R &&& C)).testBit n = (R.testBit n && !C.testBit n) := by
  have hs : (R &&& C) &&& R = R &&& C := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and]
    cases R.testBit j <;> cases C.testBit j <;> rfl
  rw [snd_sub_bit R (R &&& C) hs n, Nat.testBit_and]
  cases R.testBit n <;> cases C.testBit n <;> rfl
theorem snd_firstPair (R : Nat) (x : Fin 5 × Fin 5) (h : firstPair R = some x) :
    R.testBit (5*x.1.val+x.2.val) = true := by
  unfold firstPair at h
  have := List.find?_some h
  simpa using this
theorem noCover_sound (d R : Nat) (h : noCover d R = true) (S : Finset M)
    (cov : ∀ i i' : Fin 5, R.testBit (5*i.val+i'.val) = true → ∃ m ∈ S, bit m i = true ∧ bit m i' = false) :
    d < S.card := by
  induction d generalizing R S with
  | zero =>
    simp only [noCover, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    obtain ⟨m, hm, -⟩ := cov x.1 x.2 (snd_firstPair R x hx)
    exact Finset.card_pos.mpr ⟨m, hm⟩
  | succ d ih =>
    unfold noCover at h
    cases hx : firstPair R with
    | none => rw [hx] at h; exact absurd h Bool.false_ne_true
    | some x =>
      rw [hx] at h
      simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
      obtain ⟨m, hm, hm1, hm2⟩ := cov x.1 x.2 (snd_firstPair R x hx)
      have hm' := h m
      rw [hm1, hm2] at hm'
      simp only [Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] at hm'
      have cov' : ∀ i i' : Fin 5, (R - (R &&& coverMask m)).testBit (5*i.val+i'.val) = true →
          ∃ m' ∈ S.erase m, bit m' i = true ∧ bit m' i' = false := by
        intro i i' hii
        rw [snd_diff_bit, Bool.and_eq_true, coverMask, pairMask_spec] at hii
        obtain ⟨hR, hC⟩ := hii
        obtain ⟨m', hm'S, h1, h2⟩ := cov i i' hR
        refine ⟨m', Finset.mem_erase.mpr ⟨?_, hm'S⟩, h1, h2⟩
        rintro rfl
        rw [h1, h2] at hC
        exact absurd hC (by decide)
      have := ih _ hm' (S.erase m) cov'
      rw [Finset.card_erase_of_mem hm] at this
      omega
theorem snd_rho_fold (R : Nat) (S : Finset M) (hS : ∀ d, noCover d R = true → d < S.card) :
    ∀ (l : List Nat) (acc : Nat), acc ≤ S.card →
      l.foldl (fun acc d => if noCover d R then d+1 else acc) acc ≤ S.card
  | [], acc, h => h
  | d :: l, acc, h => by
    rw [List.foldl_cons]
    apply snd_rho_fold R S hS l
    by_cases hd : noCover d R = true
    · rw [if_pos hd]; exact hS d hd
    · rw [if_neg hd]; exact h
theorem rhoLB_sound (R : Nat) (S : Finset M)
    (cov : ∀ i i' : Fin 5, R.testBit (5*i.val+i'.val) = true → ∃ m ∈ S, bit m i = true ∧ bit m i' = false) :
    rhoLB R ≤ S.card :=
  snd_rho_fold R S (fun d hd => noCover_sound d R hd S cov) _ 0 (Nat.zero_le _)
theorem rk_sound (P Q : Nat) : LB P Q (rk P Q) := by
  intro z fz hP hQ
  have sep : ∀ p q : Cell, p ∈ tv z → q ∉ tv z → ∃ u ∈ leaves z, p ∈ u ∧ q ∉ u := by
    intro p q hp hq
    by_contra hne
    exact hq (leaf_mono z p q
      (fun u hu hpu => Classical.byContradiction fun hqu => hne ⟨u, hu, hpu, hqu⟩) hp)
  let SR : Finset M := Finset.univ.filter
    (fun m => den false m ∈ leaves z ∧ ∃ i : Fin 5, bit m i = true ∧ ∃ i' : Fin 5, bit m i' = false)
  let SC : Finset M := Finset.univ.filter (fun m => den true m ∈ leaves z)
  have covR : ∀ i i' : Fin 5, (relRow P Q).testBit (5*i.val+i'.val) = true →
      ∃ m ∈ SR, bit m i = true ∧ bit m i' = false := by
    intro i i' h
    rw [relRow, pairMask_spec, List.any_eq_true] at h
    obtain ⟨j, -, hj⟩ := h
    rw [Bool.and_eq_true] at hj
    have hp : ((i, j) : Cell) ∈ tv z := hP hj.1
    have hq : ((i', j) : Cell) ∉ tv z := hQ (i', j) hj.2
    obtain ⟨u, hu, hpu, hqu⟩ := sep _ _ hp hq
    rcases fz u hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨m, hm⟩ := representSet a
      have eu : {p : Cell | p.1 ∈ a} = den false m := by
        ext x; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false]; exact (hm x.1).symm
      have hmi : bit m i = true := (hm i).mpr hpu
      have hmi' : bit m i' = false := by
        cases e : bit m i'
        · rfl
        · exact absurd ((hm i').mp e) hqu
      refine ⟨m, ?_, hmi, hmi'⟩
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨eu ▸ hu, i, hmi, i', hmi'⟩
    · exact absurd hpu hqu
  have covC : ∀ j j' : Fin 5, (relCol P Q).testBit (5*j.val+j'.val) = true →
      ∃ m ∈ SC, bit m j = true ∧ bit m j' = false := by
    intro j j' h
    rw [relCol, pairMask_spec, List.any_eq_true] at h
    obtain ⟨i, -, hi⟩ := h
    rw [Bool.and_eq_true] at hi
    have hp : ((i, j) : Cell) ∈ tv z := hP hi.1
    have hq : ((i, j') : Cell) ∉ tv z := hQ (i, j') hi.2
    obtain ⟨u, hu, hpu, hqu⟩ := sep _ _ hp hq
    rcases fz u hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd hpu hqu
    · obtain ⟨m, hm⟩ := representSet a
      have eu : {p : Cell | p.2 ∈ a} = den true m := by
        ext x; simp only [den, Set.mem_setOf_eq, if_true]; exact (hm x.2).symm
      have hmj : bit m j = true := (hm j).mpr hpu
      have hmj' : bit m j' = false := by
        cases e : bit m j'
        · rfl
        · exact absurd ((hm j').mp e) hqu
      refine ⟨m, ?_, hmj, hmj'⟩
      simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact eu ▸ hu
  have cR := rhoLB_sound _ SR covR
  have cC := rhoLB_sound _ SC covC
  have injR : Function.Injective (den false) := fun _ _ e => den_eq_row e
  have injC : Function.Injective (den true) := fun _ _ e => den_eq_col e
  have hdisj : Disjoint (SR.image (den false)) (SC.image (den true)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨m', -, e⟩ := Finset.mem_image.mp hu2
    simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨-, i, hi, i', hi'⟩ := hm
    have h1 : ((i, (0 : Fin 5)) : Cell) ∈ den true m' := by
      rw [e]; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false]; exact hi
    have h2 : ((i', (0 : Fin 5)) : Cell) ∉ den true m' := by
      rw [e]; simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false, hi']; decide
    simp only [den, Set.mem_setOf_eq, if_true] at h1 h2
    exact h2 h1
  have hsub : SR.image (den false) ∪ SC.image (den true) ⊆ (leaves z).toFinset := by
    intro u hu
    rw [List.mem_toFinset]
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
  have hcard : SR.card + SC.card ≤ (leaves z).length := by
    calc SR.card + SC.card
        = (SR.image (den false)).card + (SC.image (den true)).card := by
          rw [Finset.card_image_of_injective _ injR, Finset.card_image_of_injective _ injC]
      _ = (SR.image (den false) ∪ SC.image (den true)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (leaves z).toFinset.card := Finset.card_le_card hsub
      _ ≤ (leaves z).length := List.toFinset_card_le _
  unfold rk
  omega

namespace F9
abbrev Point := Cell
abbrev Wire := Tab
def op (b : Bool) (x y : Wire) : Wire := if b then x ∩ y else x ∪ y

lemma op_pres {x y : Wire} (b : Bool) {p q : Point}
    (hx : p ∈ x → q ∈ x) (hy : p ∈ y → q ∈ y) : p ∈ op b x y → q ∈ op b x y := by
  cases b
  · exact fun h => h.imp hx hy
  · exact fun h => ⟨hx h.1, hy h.2⟩

def ix (p : Point) : Nat := 5 * p.1.val + p.2.val

lemma ix_lt (p : Point) : ix p < 25 := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  unfold ix
  omega

lemma ix_inj : Function.Injective ix := by
  intro p q h
  have ha := p.2.isLt
  have hb := q.2.isLt
  unfold ix at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def bitmap : List Nat → Nat
  | [] => 0
  | i :: is => 2 ^ i ||| bitmap is

lemma bitmap_bit (is : List Nat) (i : Nat) : (bitmap is).testBit i = true ↔ i ∈ is := by
  induction is with
  | nil => simp [bitmap]
  | cons j js ih =>
    simp only [bitmap, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def fit (w : Wire) (P N : Nat) : Prop :=
  (∀ p, P.testBit (ix p) = true → p ∈ w) ∧
  (∀ p, N.testBit (ix p) = true → p ∉ w)

def axis (vertical : Bool) (p : Point) : Fin 5 := if vertical then p.1 else p.2
def point (vertical : Bool) (i j : Fin 5) : Point := if vertical then (i, j) else (j, i)

def slice (vertical : Bool) (P : Nat) (i : Fin 5) : Nat :=
  if vertical then (P >>> (5 * i.val)) &&& 31 else (P >>> i.val) &&& 1082401

lemma slice_bit (vertical : Bool) (P : Nat) (i j : Fin 5) :
    (slice vertical P i).testBit (if vertical then j.val else 5 * j.val) =
      P.testBit (ix (point vertical i j)) := by
  have hr : (31 : Nat).testBit j.val = true := by
    fin_cases j <;> decide
  have hc : (1082401 : Nat).testBit (5 * j.val) = true := by
    fin_cases j <;> decide
  cases vertical <;> simp [slice, point, ix, hr, hc, Nat.add_comm]

lemma slice_witness (vertical : Bool) (P N : Nat) (i j : Fin 5)
    (h : slice vertical P i &&& slice vertical N j ≠ 0) :
    ∃ k : Fin 5, P.testBit (ix (point vertical i k)) = true ∧
      N.testBit (ix (point vertical j k)) = true := by
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and, Bool.and_eq_true] at hn
  have matrix :
      ∀ m : Fin 21, (1082401 : Nat).testBit m.val = true →
        ∃ k : Fin 5, m.val = 5 * k.val := by decide +kernel
  cases vertical
  · have hn0 := hn.1
    simp only [slice, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn21 : n < 21 := by
      by_contra hge
      have hf : (1082401 : Nat).testBit n = false := by
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by decide : 1082401 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hf] at hn0
    obtain ⟨k, hk⟩ := matrix ⟨n, hn21⟩ hn0.2
    change n = 5 * k.val at hk
    have h₁ := slice_bit false P i k
    have h₂ := slice_bit false N j k
    simp only [Bool.false_eq_true, ite_false] at h₁ h₂
    rw [hk, h₁, h₂] at hn
    exact ⟨k, hn⟩
  · have hn0 := hn.1
    simp only [slice, ite_true, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn5 : n < 5 := by
      have hn' := hn0.2
      rwa [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at hn'
    exact ⟨⟨n, hn5⟩, by simpa only [← slice_bit true, ite_true] using hn⟩

def pairBits (p : Fin 5 → Fin 5 → Bool) : Nat :=
  bitmap ((List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (p i)).map fun j => ix (i, j))

lemma pairBits_bit (p : Fin 5 → Fin 5 → Bool) (i j : Fin 5) :
    (pairBits p).testBit (ix (i, j)) = p i j := by
  apply Bool.eq_iff_iff.mpr
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    have hpair : (a, b) = (i, j) := ix_inj he
    have ha' : a = i := congrArg Prod.fst hpair
    have hb' : b = j := congrArg Prod.snd hpair
    subst a
    subst b
    exact (List.mem_filter.mp hb).2
  · intro h
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩⟩

lemma pairBits_subset {p q : Fin 5 → Fin 5 → Bool}
    (h : ∀ i j, p i j = true → q i j = true) :
    pairBits p &&& pairBits q = pairBits p := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hbit : (pairBits p).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hbit)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [pairBits_bit] at hbit
    rw [pairBits_bit, h i j hbit]
    simp

def req (vertical : Bool) (P N : Nat) : Nat :=
  pairBits (fun i j => slice vertical P i &&& slice vertical N j != 0)

def maskCut (r : Fin 32) : Nat :=
  (#[0x0, 0x1e, 0x3a0, 0x39c, 0x6c00, 0x681a, 0x6720, 0x6318,
     0xb8000, 0xb0016, 0xa82a0, 0xa0294, 0x9cc00, 0x94812, 0x8c620, 0x84210,
     0xf00000, 0xe0000e, 0xd001a0, 0xc0018c, 0xb02c00, 0xa0280a, 0x902520, 0x802108,
     0x738000, 0x630006, 0x5280a0, 0x420084, 0x318c00, 0x210802, 0x108420, 0x0]
       : Array Nat)[r.val]!

lemma maskCut_eval : ∀ r : Fin 32,
    maskCut r = pairBits (fun i j => r.val.testBit i.val && !(r.val.testBit j.val)) := by
  decide +kernel

def joinCut (rs : List (Fin 32)) : Nat :=
  rs.foldr (fun r c => maskCut r ||| c) 0

lemma joinCut_bit (rs : List (Fin 32)) (i j : Fin 5) :
    (joinCut rs).testBit (ix (i, j)) = (rs.any fun r =>
      r.val.testBit i.val && !(r.val.testBit j.val)) := by
  induction rs with
  | nil => simp [joinCut]
  | cons r rs ih =>
    change (maskCut r ||| joinCut rs).testBit (ix (i, j)) = _
    simp only [Nat.testBit_or, maskCut_eval, pairBits_bit, ih, List.any_cons]

def admits (rs cs : List (Fin 32)) (p q : Point) : Prop :=
  (∀ r ∈ rs, r.val.testBit p.1.val = true → r.val.testBit q.1.val = true) ∧
  (∀ c ∈ cs, c.val.testBit p.2.val = true → c.val.testBit q.2.val = true)

def supported (rs cs : List (Fin 32)) (w : Wire) : Prop :=
  ∀ p q, admits rs cs p q → p ∈ w → q ∈ w

lemma req_subset {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (b : Bool) :
    req b P N &&& joinCut (if b then rs else cs) = req b P N := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hn : (req b P N).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hn)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [req, pairBits_bit] at hn
    have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hn
    obtain ⟨k, hp, hq⟩ := slice_witness b P N i j hne
    rw [joinCut_bit]
    have hm := hf.1 _ hp
    have hnm := hf.2 _ hq
    have hsep : ¬ admits rs cs (point b i k) (point b j k) :=
      fun ha => hnm (hs _ _ ha hm)
    have hsep' : ¬ ∀ r ∈ (if b then rs else cs),
        r.val.testBit i.val = true → r.val.testBit j.val = true := by
      intro h
      apply hsep
      cases b
      · exact ⟨fun _ _ h => h, h⟩
      · exact ⟨h, fun _ _ h => h⟩
    have he : (List.any (if b then rs else cs) (fun r =>
        r.val.testBit i.val && !(r.val.testBit j.val))) = true := by
      push Not at hsep'
      obtain ⟨r, hr, h₁, h₂⟩ := hsep'
      exact List.any_eq_true.mpr ⟨r, hr, by simp [h₁, show r.val.testBit j.val = false by simpa using h₂]⟩
    simp [he]

lemma axisMask (s : Set (Fin 5)) : ∃ r : Fin 32, ∀ i : Fin 5,
    r.val.testBit i.val = true ↔ i ∈ s := by
  classical
  let l := ((List.finRange 5).filter fun i => i ∈ s).map Fin.val
  have hl : bitmap l < 32 := by
    change bitmap l < 2 ^ 5
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := (bitmap_bit l i).mp h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.not_le_of_lt k.isLt hi
  refine ⟨⟨bitmap l, hl⟩, fun i => ?_⟩
  change (bitmap l).testBit i.val = true ↔ i ∈ s
  rw [bitmap_bit]
  simp only [l, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext he) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

def cap1 : List (Nat × Nat) := [
  (1, 0x4189228),
  (2, 0x81a1281),
  (3, 0x101a800b),
  (4, 0x9002ab),
  (5, 0x2244914),
  (7, 0x8260981),
  (8, 0x10264007),
  (9, 0xa00197),
  (10, 0x2414454),
  (11, 0x4418468),
  (13, 0x1041c00e),
  (14, 0xc0007e),
  (15, 0x3002d50),
  (16, 0x5003660),
  (17, 0x9003b80),
  (19, 0x18003f0),
  (20, 0x22056c00),
  (21, 0x2409b400),
  (22, 0x280e3800),
  (23, 0x300fc000)]

def cap2 : List (Nat × Nat) := [
  (1, 0x14474b885c5fff800400ebf86211dfc2a17fb22fc22f5d9abe2a794f4574edf6a3d8f86),
  (2, 0x18784ba0687fff839fe0010068135fcbf851c43fcf84673adf3c489f54b65bf1ed61e2d),
  (3, 0x1f804b014d7fff869fe1abf8ff00080228431e9246a6ffa2fe7cf983111d77e3c78b2db),
  (4, 0x9092cba8052604900da40971ea500f1aab53febfcfafff000f6ac9d355fff016ad7b3ff),
  (5, 0x2225d5449a90017ffc02760fd124f07e54acfd48be59db4f31d517a4fa6abd7e52f4dc6),
  (7, 0x28791560b0b073ffffe004081826b17ff8b14459ff912e2f69fc0c95f8ce571fdf211eb),
  (8, 0x2f81150193b0d3ffffe3561fff00204018870d90d4d3bf6973fc9f81321bda3fc47765d),
  (9, 0xa0939564032201b029a4143b996023785ebf4dd9ffdbff000bd59cb53afff1605fa7e7f),
  (10, 0x422ce6162ac00809f05fff07c58f40a557ccfd64397cf355d087b7a8afa3bae97cf4c3d),
  (11, 0x444f261a34c13e00405ffff8068f8485a7ff3267217f3c95e40bfb4a8fc5e68fbf981bb),
  (13, 0x4f88260327c1ae0d707fffffff08008438061b8631e2bfd4724fff82231fac223ffe6d6),
  (14, 0xc09aa61c07020c1060ec187387c806b5ff0e3be739ffff0006cfb36aa3fff0efc09efd7),
  (15, 0x10324f857c808006e821ba08615fff83f47e8fff83e7cc0e78091267cffe937c9528f9fb),
  (16, 0x10547389bd00dd040021bc0c426ffffc187ffa3ffc07f00f98422627fcff1ca9da05ff3d),
  (17, 0x1097838e3e00de06f0310008438fffffff830c3ffff8000fe0930447ffcfe0d103b6ffe6),
  (19, 0x18192b8fc000e0070039c00e73ff00739c738e3ffffffc0000db3667cccfff1ddfbf0927),
  (20, 0x1f224c0fffff0007ffc1fff07c0fff83e07c0fc00000000fff1c387f0ff000e1e3c7f1f8),
  (21, 0x1f44700ffffffff80001ffff800ffffc007ff0000000000fffe03f87f0f000fe03f8fe38),
  (22, 0x1f87800ffffffffffffe0000000fffffff8000000000000fffffc007ff0000fffc00ffc0),
  (23, 0x1ff8000ffffffffffffffffffff00000000000000000000ffffffff8000000ffffff0000)]

def cap3 : List (Nat × Nat) := [
  (1, 0xabfc0f5a3ff7ff7ffff8012218fffedd47fffb77ffdf7be1e3dfe3711fff591ffcffffffc3f3ff188fe9dfffefd91dfdffffddbafffffbe8fff7f3df57f7a3fffffdff5ffe7eb5fdefa8f7fde8f),
  (2, 0x4aafde05a5ffefbfffffb1fffc00910de4bfffffdbbebfe867cffebbf4d1bea37dfefffffd5fc6fffa3f77c727fea36bffff76fff6fa8ffffffcfdfe1fff1ef7ffff3fd3bfbfe7ffeb8fd5ffc7bd),
  (3, 0xa2eb4aada9ff6fffffffb2fffd97fffff0042435d9f7dbfea37644773cd3ffffc3fffffffecd4ffffd5ab7fff97fdf47bc0fbfedff7c33c63d1bffffffffffffffff497fff8abfffc7b9ffffebd7),
  (4, 0x12e2ddeff802146db7fe794fbed27dfbdf53fe777fbffffff5d8bff5bfa7fcbdf42f79457c0bfbff39e3f7fcf6fffffc7bc3ffffffff9518f57fd2c5c73ffaf5c6ad6ffffffffffffffffffffffff),
  (5, 0x155e395ede5fbfee0048ffffe2f97f7ebbcbfdfaff7feef99e3c37fec3befd8cffdb87e7ffffffec61ebcefbfffd8cfdeff7ffdedbfffefbeaefffa7ecbdffabbfebfffffff55f2f7ff66aef7fea),
  (7, 0x5556fe12de9ffdbec7fffffffc402262ebd3ffffefaebff079f2bbfff7278f269fff2bfa5ffffffffbc5fbdff19b26b6fddbfffffdd877ffff3ffefb3b97ffccf7cdffffffde7ff3ff9df3a5fff3),
  (8, 0xa5726b3adf1fbdfecbfffffffefa7ffff2004989ede7ddfba95e7644ef2f9ffffc3fd9aafffffffffdb2ebe5ffffdfb87eff03f77fe98d61f3fc9ffffffffffd19ffffffff99f5e5ffc7fff3fffc),
  (9, 0x13654ff7f900294dc53efdff9ee7c6ff6fbe3ebebffeffffdd7a35bfffbc97fdfac3d97f7fca2be0e77c5fffff3bbfff87fff0ffffffe0875fc47fcc38fcffff3ffff24fa7fffffffffffffffffff),
  (10, 0x1d98835cf7fe4fbee20116f2ff7ffff1f3ffc9efefe7fef79e6cd8daafffc7ee87f7eec5dff55f36ffffffff09ffee87f77fddb7ffeffee79fff6d7ffceebd5ffdd7fb68fdbffffffffe77cdaf57f),
  (11, 0x1d99185f37fe8ff77bcbf880457ffffe35ffd1fdf7ff9f7de78f1ab8d7fffe370b7ff6abf2f62fdf7fffffffffc4770bfbb6effbfffdff79e7fbbebfff372e7fee63ffb3fe7fffffffff9bf1cb9ff),
  (13, 0x1e1e127ab7ff0fb7fbd3fef4ffffffffffc0012ddc4f3f9ff80ffcdcdfc0e73ffffe1f339bf99d9f8ffffffffffffff3fc3bfeff81fb7f81f80ffff0fffffffff0ff3c3fccdfffffffffe3fff3e7f),
  (14, 0x1fe01b7ffe000d2793e37cf8dff7fcfb77ffe13fff6fbffffff01f1f18fffffff3ba1fc5fffe2fffffe057c38de67ffffc3fffff87fffffe000c303fffc7cf9ffffffffffffe198ffffffffffffff),
  (15, 0x1fffe39cc7fff0381c0007ff69bffb4dfbffffc7ebf5ffe7ffffe01fe0ff07c7fc3deffedc3fc63bf7ff9877eff8fffffffc0ffefff7fffffff03f3f3ff80fffff7bdfc2f76fe1ebaf57fffffffff),
  (16, 0x1ffffc1f07fff1c01ffda70001bffb8fbdfffff8f3ffd7f9ffffffe000fff807ffc1f7f8e37ff7c1fbffe0bbf1ff7fffffffff037ffeffffffffc03fcffff01fff83effcfbb7fe0dcb9ffffffffff),
  (17, 0x1fffffe007fffe001ffdc7ff71f8000dbefffffffc79e7fe7fffffffff000007fffe07ff03bff81dfc7fff03feffbffffffffffff81b7fffffffffc00fffffe03ffc0fff03c7fff1f3e7fffffffff),
  (19, 0x1ffffffff80000001ffe07ff81fffc0ffffffe36fb7df7fffffffffffffffff8000007fffc3fffe1ffffffc3fffffffc003f0fc3fe1ffffffffffffff00000003ffffffffffffffffffffc01fffff),
  (20, 0x1fffffffffffffffe00007fffe3ffff1c0ffffc70381f8007ffffffffffffffffffff800003ffffe007ffffc00ffc7ffffc00ffc7fe3ffffffffffffffffffffc0000ffffc07fffe03fffffe03fff),
  (21, 0x1ffffffffffffffffffff800003ffffe00fffff803fe00007fffffffffffffffffffffffffc00000007fffffff0007fffffff0007ffc7ffffffffffffffffffffffff0000007fffffc07fffffc07f),
  (22, 0x1fffffffffffffffffffffffffc0000000fffffffc0000007fffffffffffffffffffffffffffffffff800000000007ffffffffff80007ffffffffffffffffffffffffffffff800000007fffffff80),
  (23, 0x1fffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffff8000000000000007ffffffffffffffffffffffffffffffffffffff8000000000)]

def filterCovers (q : Nat) (cs : List (Nat × Nat)) : Nat :=
  cs.foldr (fun (i, m) acc => if q.testBit i then m &&& acc else acc)
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def canCover (cs : List (Nat × Nat)) (q : Nat) : Bool := filterCovers q cs != 0

lemma filter_mono {q r : Nat} (h : ∀ i, q.testBit i = true → r.testBit i = true)
    (cs : List (Nat × Nat)) (k : Nat) :
    (filterCovers r cs).testBit k = true → (filterCovers q cs).testBit k = true := by
  induction cs with
  | nil => exact id
  | cons c cs ih =>
    obtain ⟨i, m⟩ := c
    simp only [filterCovers, List.foldr_cons]
    by_cases hq : q.testBit i = true
    · simp only [hq, h i hq, ite_true, Nat.testBit_and, Bool.and_eq_true]
      exact fun h₁ => ⟨h₁.1, ih h₁.2⟩
    · rw [ite_eq_right hq]
      by_cases hr : r.testBit i = true
      · simp only [hr, ite_true, Nat.testBit_and, Bool.and_eq_true]
        exact fun h₁ => ih h₁.2
      · rw [ite_eq_right hr]
        exact ih

lemma canCover_of {xs : List (Nat × Nat)} {q r : Nat} (h : q &&& r = q)
    (hc : canCover xs r = true) : canCover xs q = true := by
  have h₁ : filterCovers r xs ≠ 0 := by simpa [canCover] using hc
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h₁
  have hqr (i : Nat) (hi : q.testBit i = true) : r.testBit i = true := by
    have hh := congrArg (fun x => Nat.testBit x i) h
    simpa only [Nat.testBit_and, hi, Bool.true_and] using hh
  have h₂ := filter_mono hqr xs k hk
  have hn : filterCovers q xs ≠ 0 := by
    intro he
    rw [he] at h₂
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h₂
  simpa [canCover] using hn

set_option maxHeartbeats 50000 in
lemma cap1_ok : ∀ a : Fin 32, canCover cap1 (joinCut [a]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000 in
lemma cap2_ok : ∀ a b : Fin 32, canCover cap2 (joinCut [a, b]) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000 in
lemma cap3_ordered : ∀ a b c : Fin 32, a ≤ b → b ≤ c →
    canCover cap3 (joinCut [a, b, c]) = true := by
  decide +kernel

lemma cap3_ok (a b c : Fin 32) : canCover cap3 (joinCut [a, b, c]) = true := by
  rcases le_total a b with h | h
  · rcases le_total b c with h' | h'
    · exact cap3_ordered a b c h h'
    · rcases le_total a c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered a c b h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c a b h'' h
  · rcases le_total a c with h' | h'
    · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b a c h h'
    · rcases le_total b c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b c a h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c b a h'' h

def axisCost (q : Nat) : Nat :=
  if q = 0 then 0 else if canCover cap1 q then 1 else
    if canCover cap2 q then 2 else if canCover cap3 q then 3 else 4

lemma axisCost_sound {q : Nat} {xs : List (Fin 32)} (h : q &&& joinCut xs = q) :
    axisCost q ≤ xs.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · have hq : q = 0 := by simpa [joinCut, eq_comm] using h
    simp [axisCost, hq]
  · have h₁ := canCover_of h (cap1_ok a)
    simp [axisCost, h₁]
    split <;> omega
  · have h₂ := canCover_of h (cap2_ok a b)
    unfold axisCost
    simp only [h₂, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · have h₃ := canCover_of h (cap3_ok a b c)
    unfold axisCost
    simp only [h₃, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · unfold axisCost
    split_ifs <;> simp only [List.length_cons] <;> omega

def lower (P N : Nat) : Nat :=
  max 1 (axisCost (req true P N) + axisCost (req false P N))

lemma lower_sound {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (hpos : 0 < rs.length + cs.length) :
    lower P N ≤ rs.length + cs.length := by
  have hr := axisCost_sound (req_subset hs hf true)
  have hc := axisCost_sound (req_subset hs hf false)
  exact max_le (by omega) (Nat.add_le_add hr hc)

def cuts (p : Nat) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (cuts p n).flatMap fun (a, b) => [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)]
    else cuts p n

lemma findCut (p : Nat) (s : Nat → Prop) (n : Nat) :
    ∃ ab ∈ cuts p n, ∀ i,
      (ab.1.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ s i) ∧
      (ab.2.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ ¬ s i) := by
  classical
  induction n with
  | zero => exact ⟨(0, 0), by simp [cuts], fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab, h⟩ := ih
    by_cases hp : p.testBit n = true
    · by_cases hs : s n
      · refine ⟨(a ||| 2 ^ n, b), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).2, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
      · refine ⟨(a, b ||| 2 ^ n), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).1, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
    · refine ⟨(a, b), by simpa [cuts, hp] using hab, fun i => ?_⟩
      rcases eq_or_ne n i with rfl | hi
      · simp [(h n).1, (h n).2, hp]
      · have hle : i < n + 1 ↔ i < n := by omega
        simp [(h i).1, (h i).2, hle]

lemma wireCut (p : Nat) (w : Wire) :
    ∃ ab ∈ cuts p 25, ∀ x : Point,
      (ab.1.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∈ w) ∧
      (ab.2.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∉ w) := by
  obtain ⟨ab, hab, h⟩ := findCut p (fun i => ∃ x ∈ w, ix x = i) 25
  refine ⟨ab, hab, fun x => ?_⟩
  have he : (∃ y ∈ w, ix y = ix x) ↔ x ∈ w :=
    ⟨fun ⟨y, hy, h⟩ => ix_inj h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  simpa only [ix_lt x, true_and, he] using h (ix x)

lemma bit_mono {a b : Nat} (h : a &&& b = a) (k : Nat) (hk : a.testBit k = true) :
    b.testBit k = true := by
  have h' := congrArg (fun x : Nat => x.testBit k) h
  simpa only [Nat.testBit_and, hk, Bool.true_and] using h'

lemma req_mono (b : Bool) {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    req b P N &&& req b P' N' = req b P N := by
  apply pairBits_subset
  intro i j hij
  have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hij
  obtain ⟨k, hk, hk'⟩ := slice_witness b P N i j hne
  have hbut : slice b P' i &&& slice b N' j ≠ 0 := by
    intro h
    have h' := congrArg (fun x : Nat => x.testBit (if b then k.val else 5 * k.val)) h
    simp only [Nat.testBit_and, slice_bit, bit_mono hp _ hk, bit_mono hn _ hk',
      Bool.and_self, Nat.zero_testBit] at h'
    contradiction
  simpa using hbut

set_option maxHeartbeats 100000 in
lemma axisCost_mono {q r : Nat} (h : q &&& r = q) : axisCost q ≤ axisCost r := by
  have h0 : r = 0 → q = 0 := by intro hr; simpa [hr, eq_comm] using h
  have h1 : canCover cap1 r = true → canCover cap1 q = true := canCover_of h
  have h2 : canCover cap2 r = true → canCover cap2 q = true := canCover_of h
  have h3 : canCover cap3 r = true → canCover cap3 q = true := canCover_of h
  unfold axisCost
  split_ifs <;> grind

lemma lower_mono {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    lower P N ≤ lower P' N' := by
  apply max_le_max le_rfl
  exact Nat.add_le_add (axisCost_mono (req_mono true hp hn)) (axisCost_mono (req_mono false hp hn))

def pruned (p : Nat) (ok : Nat → Nat → Bool) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (pruned p ok n).flatMap fun (a, b) =>
        [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)].filter fun (c, d) => ok c d
    else pruned p ok n

lemma or_contains_left (a b : Nat) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> simp

lemma mem_pruned {p n a b : Nat} {ok : Nat → Nat → Bool}
    (hmon : ∀ a b c d, a &&& c = a → b &&& d = b → ok c d = true → ok a b = true)
    (hab : (a, b) ∈ cuts p n) (hok : ok a b = true) : (a, b) ∈ pruned p ok n := by
  induction n generalizing a b with
  | zero => simpa only [pruned, cuts] using hab
  | succ n ih =>
    by_cases hp : p.testBit n = true
    · simp only [cuts, hp, ite_true, List.mem_flatMap] at hab
      obtain ⟨⟨c, d⟩, hcd, hor⟩ := hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
      simp only [pruned, hp, ite_true, List.mem_flatMap]
      have hok' : ok c d = true := by
        rcases hor with h | h
        · cases h
          exact hmon _ _ _ _ (or_contains_left _ _) (Nat.and_self _) hok
        · cases h
          exact hmon _ _ _ _ (Nat.and_self _) (or_contains_left _ _) hok
      exact ⟨(c, d), ih hcd hok', List.mem_filter.mpr ⟨by simpa using hor, hok⟩⟩
    · simp only [cuts, pruned, ite_eq_right hp] at hab ⊢
      exact ih hab hok

def okCut (k P N : Nat) (b : Bool) (a c : Nat) : Bool :=
  if b then decide (lower P c + lower P a ≤ k) else decide (lower a N + lower c N ≤ k)

lemma okCut_mono (k P N : Nat) (b : Bool) (a c a' c' : Nat)
    (ha : a &&& a' = a) (hc : c &&& c' = c) :
    okCut k P N b a' c' = true → okCut k P N b a c = true := by
  cases b <;> simp only [okCut, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq]
  · have h₁ := lower_mono ha (Nat.and_self N)
    have h₂ := lower_mono hc (Nat.and_self N)
    omega
  · have h₁ := lower_mono (Nat.and_self P) ha
    have h₂ := lower_mono (Nat.and_self P) hc
    omega

lemma pairBits_at (f : Fin 5 → Fin 5 → Bool) (n : Nat) :
    (pairBits f).testBit n = true ↔ ∃ i j, ix (i, j) = n ∧ f i j = true := by
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    exact ⟨i, j, he, (List.mem_filter.mp hj).2⟩
  · rintro ⟨i, j, he, hj⟩
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hj⟩, he⟩⟩

lemma pairBits_or (f g : Fin 5 → Fin 5 → Bool) :
    pairBits (fun i j => f i j || g i j) = pairBits f ||| pairBits g := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, Bool.or_eq_true, pairBits_at]
  constructor
  · rintro ⟨i, j, h, hf | hg⟩
    · exact Or.inl ⟨i, j, h, hf⟩
    · exact Or.inr ⟨i, j, h, hg⟩
  · rintro (⟨i, j, h, hf⟩ | ⟨i, j, h, hg⟩)
    · exact ⟨i, j, h, Or.inl hf⟩
    · exact ⟨i, j, h, Or.inr hg⟩

lemma slice_or (b : Bool) (x y : Nat) (i : Fin 5) :
    slice b (x ||| y) i = slice b x i ||| slice b y i := by
  cases b <;> simp [slice, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

lemma req_or_left (b : Bool) (P Q N : Nat) :
    req b (P ||| Q) N = req b P N ||| req b Q N := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  tauto

lemma req_or_right (b : Bool) (P N M : Nat) :
    req b P (N ||| M) = req b P N ||| req b P M := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
  tauto

abbrev CutState := Nat × Nat × Nat

def packSide (b : Bool) (P N s : Nat) : CutState :=
  if b then (s, req true P s, req false P s) else (s, req true s N, req false s N)

def addSide (x y : CutState) : CutState :=
  (x.1 ||| y.1, x.2.1 ||| y.2.1, x.2.2 ||| y.2.2)

def sideCost (x : CutState) : Nat := max 1 (axisCost x.2.1 + axisCost x.2.2)

lemma pack_zero (b : Bool) (P N : Nat) : packSide b P N 0 = (0, 0, 0) := by
  have hnil (l : List (Fin 5)) : l.flatMap (fun _ => ([] : List Nat)) = [] := by
    induction l <;> simp [*]
  cases b <;> simp [packSide, req, slice, pairBits, hnil, bitmap]

lemma pack_or (b : Bool) (P N a x : Nat) :
    addSide (packSide b P N a) (packSide b P N x) = packSide b P N (a ||| x) := by
  cases b <;> simp [packSide, addSide, req_or_left, req_or_right]

lemma packed_ok (b : Bool) (k P N a c : Nat) :
    (decide (sideCost (packSide b P N a) + sideCost (packSide b P N c) ≤ k)) =
      okCut k P N b a c := by
  cases b <;> simp [sideCost, packSide, okCut, lower, Nat.add_comm]

def packedCuts (k P N : Nat) (b : Bool) : Nat → List (CutState × CutState)
  | 0 => [((0, 0, 0), (0, 0, 0))]
  | n + 1 =>
    if (if b then N else P).testBit n then
      let z := packSide b P N (2 ^ n)
      (packedCuts k P N b n).flatMap fun (a, c) =>
        [(addSide a z, c), (a, addSide c z)].filter fun (x, y) =>
          decide (sideCost x + sideCost y ≤ k)
    else packedCuts k P N b n

lemma packedCuts_eq (k P N : Nat) (b : Bool) (n : Nat) :
    packedCuts k P N b n =
      (pruned (if b then N else P) (okCut k P N b) n).map
        fun (a, c) => (packSide b P N a, packSide b P N c) := by
  induction n with
  | zero => simp [packedCuts, pruned, pack_zero]
  | succ n ih =>
    by_cases h : (if b then N else P).testBit n = true
    · simp only [packedCuts, pruned, h, ite_true, ih]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1
      funext q
      obtain ⟨a, c⟩ := q
      let f := fun (p : Nat × Nat) => (packSide b P N p.1, packSide b P N p.2)
      have hmap : [(addSide (packSide b P N a) (packSide b P N (2 ^ n)), packSide b P N c),
          (packSide b P N a, addSide (packSide b P N c) (packSide b P N (2 ^ n)))] =
          [(a ||| 2 ^ n, c), (a, c ||| 2 ^ n)].map f := by
        simp [f, pack_or]
      rw [hmap, List.filter_map]
      have hpred : (fun (x : CutState × CutState) => decide (sideCost x.1 + sideCost x.2 ≤ k)) ∘ f =
          (fun x : Nat × Nat => okCut k P N b x.1 x.2) := by
        funext x
        exact packed_ok b k P N x.1 x.2
      rw [hpred]
    · simp only [packedCuts, pruned, h, Bool.false_eq_true, ite_false, ih]

def fastPruned (k P N : Nat) (b : Bool) : List (Nat × Nat) :=
  (packedCuts k P N b 25).map fun (a, c) => (a.1, c.1)

lemma fastPruned_eq (k P N : Nat) (b : Bool) :
    fastPruned k P N b = pruned (if b then N else P) (okCut k P N b) 25 := by
  rw [fastPruned, packedCuts_eq, List.map_map]
  apply List.map_id''
  rintro ⟨a, c⟩
  cases b <;> rfl

inductive Fm : Nat → Wire → Prop where
  | leaf (w : Wire) : w ∈ free → Fm 1 w
  | join (i j : Nat) (u v : Wire) (b : Bool) : Fm i u → Fm j v → Fm (i + j) (op b u v)

lemma Fm_supp {k : Nat} {w : Wire} (h : Fm k w) :
    ∃ rs cs : List (Fin 32), rs.length + cs.length = k ∧ 0 < k ∧ supported rs cs w := by
  induction h with
  | leaf w hw =>
    rcases hw with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨r, hr⟩ := axisMask s
      exact ⟨[r], [], rfl, by decide, fun p q h hp => (hr _).mp (h.1 r (by simp) ((hr _).mpr hp))⟩
    · obtain ⟨c, hc⟩ := axisMask s
      exact ⟨[], [c], rfl, by decide, fun p q h hp => (hc _).mp (h.2 c (by simp) ((hc _).mpr hp))⟩
  | join i j u v b _ _ iu iv =>
    obtain ⟨rs, cs, hlen, hi, hs⟩ := iu
    obtain ⟨rt, ct, hlen', hj, ht⟩ := iv
    refine ⟨rs ++ rt, cs ++ ct, by simp only [List.length_append]; omega, by omega, ?_⟩
    intro p q hp
    apply op_pres
    · exact hs p q ⟨fun r hr => hp.1 r (List.mem_append_left _ hr),
        fun c hc => hp.2 c (List.mem_append_left _ hc)⟩
    · exact ht p q ⟨fun r hr => hp.1 r (List.mem_append_right _ hr),
        fun c hc => hp.2 c (List.mem_append_right _ hc)⟩

lemma Fm_lower {k : Nat} {w : Wire} (h : Fm k w) {P N : Nat} (hf : fit w P N) : lower P N ≤ k := by
  obtain ⟨rs, cs, hn, hk, hs⟩ := Fm_supp h
  simpa only [hn] using lower_sound hs hf (by omega)

def NoF (k P N : Nat) : Prop := ∀ w, Fm k w → ¬ fit w P N

lemma fit_mono {w : Wire} {P N P' N' : Nat} (hf : fit w P' N') (hp : P &&& P' = P) (hn : N &&& N' = N) :
    fit w P N :=
  ⟨fun p h => hf.1 p (bit_mono hp _ h), fun p h => hf.2 p (bit_mono hn _ h)⟩

lemma NoF_mono {k P N P' N' : Nat} (h : NoF k P N) (hp : P &&& P' = P) (hn : N &&& N' = N) :
    NoF k P' N' := fun w hw hf => h w hw (fit_mono hf hp hn)

lemma NoF_low {k P N : Nat} (h : k < lower P N) : NoF k P N :=
  fun _ hw hf => absurd (Fm_lower hw hf) (by omega)

def CutOK (k X Y X' Y' : Nat) : Prop :=
  ∀ i j, i + j = k → lower X Y ≤ i → lower X' Y' ≤ j → NoF i X Y ∨ NoF j X' Y'

lemma cut_ok {k lo hi X Y X' Y' : Nat} (hlo : lower X Y = lo) (hhi : lower X' Y' = hi)
    (h : ∀ off, off < k + 1 - (lo + hi) → NoF (lo + off) X Y ∨ NoF (k - (lo + off)) X' Y') :
    CutOK k X Y X' Y' := by
  intro i j hij hi hj
  have e := h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega, show k - i = j by omega] at e

lemma noF_of_cuts (k P N : Nat) (hlo : ¬ lower P N ≤ 1)
    (hf : ∀ x ∈ fastPruned k P N false, CutOK k x.1 N x.2 N)
    (ht : ∀ x ∈ fastPruned k P N true, CutOK k P x.2 P x.1) : NoF k P N := by
  intro w hw hfit
  cases hw with
  | leaf w _ => exact hlo (Fm_lower (Fm.leaf w ‹_›) hfit)
  | join i j u v b hu hv =>
    have key (a c : Nat) (hab : (a, c) ∈ cuts (if b then N else P) 25)
        (ha : fit u (if b then P else a) (if b then c else N))
        (hc : fit v (if b then P else c) (if b then a else N)) : False := by
      have hlow := Fm_lower hu ha
      have hhigh := Fm_lower hv hc
      have hok : okCut (i + j) P N b a c = true := by
        cases b <;> simp [okCut] at hlow hhigh ⊢ <;> omega
      have hm : (a, c) ∈ fastPruned (i + j) P N b := by
        rw [fastPruned_eq]
        exact mem_pruned (okCut_mono _ _ _ _) hab hok
      cases b
      · rcases hf (a, c) hm i j rfl hlow hhigh with h | h
        · exact h u hu ha
        · exact h v hv hc
      · rcases ht (a, c) hm i j rfl hlow hhigh with h | h
        · exact h u hu ha
        · exact h v hv hc
    cases b
    · obtain ⟨⟨a, c⟩, hab, h⟩ := wireCut P u
      apply key a c hab
      · exact ⟨fun x hx => ((h x).1.mp hx).2, fun x hx hu => hfit.2 x hx (Or.inl hu)⟩
      · refine ⟨fun x hx => ?_, fun x hx hv => hfit.2 x hx (Or.inr hv)⟩
        obtain ⟨hx, hn⟩ := (h x).2.mp hx
        exact (hfit.1 x hx : x ∈ u ∨ x ∈ v).resolve_left hn
    · obtain ⟨⟨c, a⟩, hab, h⟩ := wireCut N u
      apply key c a hab
      · exact ⟨fun x hx => (hfit.1 x hx).1, fun x hx => ((h x).2.mp hx).2⟩
      · refine ⟨fun x hx => (hfit.1 x hx).2, fun x hx hv => ?_⟩
        obtain ⟨hn, hu⟩ := (h x).1.mp hx
        exact hfit.2 x hn ⟨hu, hv⟩

theorem FmTr (z : Tr) (f : ∀ u ∈ leaves z, u ∈ free) : Fm (leaves z).length (tv z) := by
  induction z with
  | leaf a => exact Fm.leaf a (f a (by simp [leaves]))
  | node o a b ia ib =>
    have ha := ia (fun u hu => f u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => f u (List.mem_append_right _ hu))
    have h := Fm.join _ _ _ _ o ha hb
    change Fm ((leaves a) ++ (leaves b)).length (if o then tv a ∩ tv b else tv a ∪ tv b)
    rw [List.length_append]
    exact h

theorem fit_of_cs {w : Tab} {P Q : Nat} (h1 : cs P ⊆ w) (h2 : ∀ q ∈ cs Q, q ∉ w) : fit w P Q :=
  ⟨fun p hp => h1 hp, fun p hp => h2 p hp⟩

theorem LB_lower (P Q : Nat) : LB P Q (lower P Q) :=
  fun z f h1 h2 => Fm_lower (FmTr z f) (fit_of_cs h1 h2)

theorem LB_of_NoF {P Q k : Nat} (h : ∀ n, n < k → lower P Q ≤ n → NoF n P Q) : LB P Q k := by
  intro z f h1 h2
  by_contra hc
  have hfit := fit_of_cs h1 h2
  exact h _ (by omega) (Fm_lower (FmTr z f) hfit) _ (FmTr z f) hfit

theorem LB_mono' {P Q P' Q' k : Nat} (h : LB P Q k) (hp : P &&& P' = P) (hq : Q &&& Q' = Q) :
    LB P' Q' k :=
  fun z f h1 h2 => h z f (fun p hp' => h1 (bit_mono hp _ hp')) (fun q hq' => h2 q (bit_mono hq _ hq'))

def lookF (fs : List (Nat × Nat × Nat)) (P Q : Nat) : Nat :=
  fs.foldl (fun acc x => if (x.1 &&& P == x.1 && x.2.1 &&& Q == x.2.1) then max acc x.2.2 else acc)
    (lower P Q)

theorem lookF_sound (fs : List (Nat × Nat × Nat)) (hfs : ∀ x ∈ fs, LB x.1 x.2.1 x.2.2) (P Q : Nat) :
    LB P Q (lookF fs P Q) := by
  unfold lookF
  suffices H : ∀ acc, LB P Q acc → LB P Q (fs.foldl (fun acc x =>
      if (x.1 &&& P == x.1 && x.2.1 &&& Q == x.2.1) then max acc x.2.2 else acc) acc) from
    H _ (LB_lower P Q)
  induction fs with
  | nil => exact fun acc h => h
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun y hy => hfs y (List.mem_cons_of_mem _ hy))
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hx := LB_mono' (hfs x (by simp)) hc.1 hc.2
      intro z f h1 h2
      exact max_le (hacc z f h1 h2) (hx z f h1 h2)
    · exact hacc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk0Cf : fastPruned 4 20971649 2097684 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk0Ct : fastPruned 4 20971649 2097684 true =
    [] := by
  decide +kernel

lemma blk0 : NoF 4 20971649 2097684 := by
  refine noF_of_cuts 4 20971649 2097684 (by decide +kernel) ?_ ?_
  · rw [blk0Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk0Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Cf : fastPruned 6 21244097 2168348 false =
    [(21233793, 10304), (10304, 21233793)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk1Ct : fastPruned 6 21244097 2168348 true =
    [] := by
  decide +kernel

lemma blk1 : NoF 6 21244097 2168348 := by
  refine noF_of_cuts 6 21244097 2168348 (by decide +kernel) ?_ ?_
  · rw [blk1Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21233793) (Y := 2168348) (X' := 10304) (Y' := 2168348) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21233793) (N' := 2168348) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 10304) (Y := 2168348) (X' := 21233793) (Y' := 2168348) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21233793) (N' := 2168348) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk1Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Cf : fastPruned 8 21407937 12130108 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk2Ct : fastPruned 8 21407937 12130108 true =
    [(2692636, 9437472), (9437472, 2692636)] := by
  decide +kernel

lemma blk2 : NoF 8 21407937 12130108 := by
  refine noF_of_cuts 8 21407937 12130108 (by decide +kernel) ?_ ?_
  · rw [blk2Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk2Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21407937) (Y := 9437472) (X' := 21407937) (Y' := 2692636) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21407937) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21407937) (Y := 2692636) (X' := 21407937) (Y' := 9437472) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21407937) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Cf : fastPruned 4 17072129 525336 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk3Ct : fastPruned 4 17072129 525336 true =
    [] := by
  decide +kernel

lemma blk3 : NoF 4 17072129 525336 := by
  refine noF_of_cuts 4 17072129 525336 (by decide +kernel) ?_ ?_
  · rw [blk3Cf]
    intro x hx
    simp only [List.not_mem_nil] at hx
  · rw [blk3Ct]
    intro x hx
    simp only [List.not_mem_nil] at hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Cf : fastPruned 5 21266561 2623004 false =
    [(21266561, 0), (0, 21266561)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk4Ct : fastPruned 5 21266561 2623004 true =
    [(2623004, 0), (525852, 2097152), (2621980, 1024), (1024, 2621980), (2097152, 525852), (0, 2623004)] := by
  decide +kernel

lemma blk4 : NoF 5 21266561 2623004 := by
  refine noF_of_cuts 5 21266561 2623004 (by decide +kernel) ?_ ?_
  · rw [blk4Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21266561) (Y := 2623004) (X' := 0) (Y' := 2623004) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 2623004) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 0) (Y := 2623004) (X' := 21266561) (Y' := 2623004) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 2623004) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk4Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cut_ok (X := 21266561) (Y := 0) (X' := 21266561) (Y' := 2623004) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 2623004) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 2097152) (X' := 21266561) (Y' := 525852) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 525852) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 1024) (X' := 21266561) (Y' := 2621980) (lo := 1) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 2621980) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 2621980) (X' := 21266561) (Y' := 1024) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 2621980) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 525852) (X' := 21266561) (Y' := 2097152) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 525852) blk3 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 2623004) (X' := 21266561) (Y' := 0) (lo := 4) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 2623004) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Cf : fastPruned 7 21276865 2692636 false =
    [(21276865, 0), (21266561, 10304), (10304, 21266561), (0, 21276865)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk5Ct : fastPruned 7 21276865 2692636 true =
    [(2692636, 0), (0, 2692636)] := by
  decide +kernel

lemma blk5 : NoF 7 21276865 2692636 := by
  refine noF_of_cuts 7 21276865 2692636 (by decide +kernel) ?_ ?_
  · rw [blk5Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cut_ok (X := 21276865) (Y := 2692636) (X' := 0) (Y' := 2692636) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21276865) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21266561) (Y := 2692636) (X' := 10304) (Y' := 2692636) (lo := 4) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 2692636) blk0 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 21266561) (N' := 2692636) blk4 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 10304) (Y := 2692636) (X' := 21266561) (Y' := 2692636) (lo := 2) (hi := 4)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 2692636) blk4 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 21266561) (N' := 2692636) blk0 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 0) (Y := 2692636) (X' := 21276865) (Y' := 2692636) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21276865) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
  · rw [blk5Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21276865) (Y := 0) (X' := 21276865) (Y' := 2692636) (lo := 1) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21276865) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21276865) (Y := 2692636) (X' := 21276865) (Y' := 0) (lo := 6) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21276865) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 1, h => absurd h (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Cf : fastPruned 9 21407937 12130108 false =
    [(21407937, 0), (0, 21407937)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma blk6Ct : fastPruned 9 21407937 12130108 true =
    [(12130108, 0), (2692636, 9437472), (9437472, 2692636), (0, 12130108)] := by
  decide +kernel

lemma blk6 : NoF 9 21407937 12130108 := by
  refine noF_of_cuts 9 21407937 12130108 (by decide +kernel) ?_ ?_
  · rw [blk6Cf]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cut_ok (X := 21407937) (Y := 12130108) (X' := 0) (Y' := 12130108) (lo := 8) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk2
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 0) (Y := 12130108) (X' := 21407937) (Y' := 12130108) (lo := 1) (hi := 8)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk2
          | _ + 1, h => absurd h (by omega))
  · rw [blk6Ct]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cut_ok (X := 21407937) (Y := 0) (X' := 21407937) (Y' := 12130108) (lo := 1) (hi := 8)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr blk2
          | _ + 1, h => absurd h (by omega))
    · exact cut_ok (X := 21407937) (Y := 9437472) (X' := 21407937) (Y' := 2692636) (lo := 2) (hi := 6)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inr (NoF_mono (P' := 21407937) (N' := 2692636) blk5 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inr (NoF_mono (P' := 21407937) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 21407937) (Y := 2692636) (X' := 21407937) (Y' := 9437472) (lo := 6) (hi := 2)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl (NoF_mono (P' := 21407937) (N' := 2692636) blk1 (by decide +kernel) (by decide +kernel))
          | 1, _ => Or.inl (NoF_mono (P' := 21407937) (N' := 2692636) blk5 (by decide +kernel) (by decide +kernel))
          | _ + 2, h => absurd h (by omega))
    · exact cut_ok (X := 21407937) (Y := 12130108) (X' := 21407937) (Y' := 0) (lo := 8) (hi := 1)
        (by decide +kernel) (by decide +kernel) (fun off h => match off, h with
          | 0, _ => Or.inl blk2
          | _ + 1, h => absurd h (by omega))

theorem fitT : fit {p | table 21407937 p = true} 21407937 12146494 := by
  have h : ∀ i j : Fin 5, Nat.testBit 12146494 (5*i.val+j.val) = true → Nat.testBit 21407937 (5*i.val+j.val) = false := by
    decide
  refine ⟨fun _ hp => hp, fun p hp hm => ?_⟩
  have h2 := h p.1 p.2 hp
  change Nat.testBit 21407937 (5*p.1.val+p.2.val) = true at hm
  rw [h2] at hm
  exact Bool.false_ne_true hm

theorem lowT : lower 21407937 12146494 = 8 := by decide +kernel

theorem keyT : ∀ n, 8 ≤ n → n ≤ 9 → NoF n 21407937 12146494 := by
  intro n h1 h2
  interval_cases n
  · exact (NoF_mono (P' := 21407937) (N' := 12146494) blk2 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 21407937) (N' := 12146494) blk6 (by decide +kernel) (by decide +kernel))

theorem lbFact0 : LB 21407937 12146494 10 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 21407937 12146494 = 8 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 21407937) (N' := 12146494) blk2 (by decide +kernel) (by decide +kernel))
  · exact (NoF_mono (P' := 21407937) (N' := 12146494) blk6 (by decide +kernel) (by decide +kernel))

theorem lbFact1 : LB 21407937 2709022 7 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 21407937 2709022 = 6 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 21407937) (N' := 2709022) blk1 (by decide +kernel) (by decide +kernel))

theorem lbFact2 : LB 21397633 2709022 5 := by
  apply LB_of_NoF
  intro n h1 h2
  rw [show lower 21397633 2709022 = 4 by decide +kernel] at h2
  interval_cases n
  · exact (NoF_mono (P' := 21397633) (N' := 2709022) blk0 (by decide +kernel) (by decide +kernel))

def factsF : List (Nat × Nat × Nat) := [(21407937, 12146494, 10), (21407937, 2709022, 7), (21397633, 2709022, 5)]

theorem factsF_ok : ∀ x ∈ factsF, LB x.1 x.2.1 x.2.2 := by
  intro x hx
  simp only [factsF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact lbFact0
  · exact lbFact1
  · exact lbFact2

end F9

theorem formula9 (z : Tr) (v : tv z = {p | table 21407937 p = true})
    (f : ∀ u ∈ leaves z, u ∈ free) (sz : (leaves z).length ≤ 9) : False := by
  have hF := F9.FmTr z f
  have hfit : F9.fit (tv z) 21407937 12146494 := by rw [v]; exact F9.fitT
  have hlo := F9.Fm_lower hF hfit
  rw [F9.lowT] at hlo
  exact F9.keyT _ hlo sz _ hF hfit

def sepBy (Lm : List (Bool × M)) (p q : Cell) : Bool :=
  Lm.any fun x => bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1)
def allCells : List Cell := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)
def cellsMask (f : Cell → Bool) : Nat :=
  (List.finRange 25).foldl
    (fun acc b => if f (Fin.ofNat 5 (b.val / 5), Fin.ofNat 5 b.val) then acc ||| 2 ^ b.val else acc) 0

def unsepP (Lm : List (Bool × M)) : Nat := cellsMask fun p =>
  table 21407937 p && allCells.any fun q => !table 21407937 q && !sepBy Lm p q
def unsepQ (Lm : List (Bool × M)) : Nat := cellsMask fun q =>
  !table 21407937 q && allCells.any fun p => table 21407937 p && !sepBy Lm p q

theorem shd_fold_testBit (g : Fin 25 → Bool) (n : Nat) : ∀ (l : List (Fin 25)) (a : Nat),
    (l.foldl (fun acc b => if g b then acc ||| 2 ^ b.val else acc) a).testBit n =
      (a.testBit n || l.any fun b => g b && decide (b.val = n)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hb : g b = true
    · rw [if_pos hb, Nat.testBit_or, Nat.testBit_two_pow]
      simp only [List.any_cons, hb, Bool.true_and, Bool.or_assoc]
    · rw [if_neg hb]
      simp only [List.any_cons]
      simp [Bool.eq_false_iff.mpr hb]

theorem shd_cell : ∀ p : Cell,
    (Fin.ofNat 5 ((5*p.1.val+p.2.val)/5), Fin.ofNat 5 (5*p.1.val+p.2.val)) = p := by
  decide +kernel

theorem shd_cellsMask (f : Cell → Bool) (p : Cell) :
    (cellsMask f).testBit (5*p.1.val+p.2.val) = f p := by
  unfold cellsMask
  refine (shd_fold_testBit (fun b => f (Fin.ofNat 5 (b.val/5), Fin.ofNat 5 b.val)) _
    (List.finRange 25) 0).trans ?_
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, e⟩
    rw [e, shd_cell] at hb
    exact hb
  · intro hp
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    refine ⟨⟨5*p.1.val+p.2.val, by omega⟩, ?_, rfl⟩
    show f (Fin.ofNat 5 ((5*p.1.val+p.2.val)/5), Fin.ofNat 5 (5*p.1.val+p.2.val)) = true
    rw [shd_cell]
    exact hp

theorem shared_rect (t s : Tr) (H : Tab) (L : List Tab) (Lm : List (Bool × M))
    (v : tv t = {p | table 21407937 p = true}) (vs : tv s = H)
    (perm : (leaves t).Perm (H :: H :: L)) (hLm : ∀ u ∈ L, ∃ x ∈ Lm, u = den x.1 x.2)
    (fs : ∀ u ∈ leaves s, u ∈ free) {k : Nat} (hk : LB (unsepP Lm) (unsepQ Lm) k) :
    k ≤ (leaves s).length := by
  have key : ∀ p q : Cell, table 21407937 p = true → table 21407937 q = false →
      sepBy Lm p q = false → p ∈ H ∧ q ∉ H := by
    intro p q hp hq hs
    have hL : ∀ u ∈ L, p ∈ u → q ∈ u := by
      intro u hu hpu
      obtain ⟨x, hx, rfl⟩ := hLm u hu
      have h1 : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1)) = false := by
        cases hh : (bit x.2 (if x.1 then p.2 else p.1) && !bit x.2 (if x.1 then q.2 else q.1))
        · rfl
        · have h2 : sepBy Lm p q = true := List.any_eq_true.mpr ⟨x, hx, hh⟩
          rw [hs] at h2
          exact Bool.noConfusion h2
      change bit x.2 (if x.1 then p.2 else p.1) = true at hpu
      change bit x.2 (if x.1 then q.2 else q.1) = true
      rw [hpu] at h1
      simpa using h1
    have hall : (p ∈ H → q ∈ H) → False := by
      intro hH
      have hq' : q ∈ tv t := by
        apply leaf_mono t p q _ (by rw [v]; exact hp)
        intro u hu hpu
        have hu' := perm.subset hu
        simp only [List.mem_cons] at hu'
        rcases hu' with e | e | hu'
        · rw [e] at hpu ⊢; exact hH hpu
        · rw [e] at hpu ⊢; exact hH hpu
        · exact hL u hu' hpu
      rw [v] at hq'
      have : table 21407937 q = true := hq'
      rw [hq] at this
      exact Bool.noConfusion this
    exact ⟨by by_contra h; exact hall (fun h' => absurd h' h), fun h => hall (fun _ => h)⟩
  apply hk s fs
  · intro p hp
    change (unsepP Lm).testBit (5*p.1.val+p.2.val) = true at hp
    rw [unsepP, shd_cellsMask] at hp
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨hp1, q, _, hq1, hq2⟩ := hp
    rw [vs]
    exact (key p q hp1 hq1 hq2).1
  · intro q hq
    change (unsepQ Lm).testBit (5*q.1.val+q.2.val) = true at hq
    rw [unsepQ, shd_cellsMask] at hq
    simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hq
    obtain ⟨hq1, p, _, hp1, hp2⟩ := hq
    rw [vs]
    exact (key p q hp1 hq1 hp2).2

theorem shared_family (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) :
    ∃ r ∈ rows, ∃ c ∈ cols, (L ++ leaves s).length = 8 ∧
      covers (L ++ leaves s).toFinset r.toFinset c.toFinset := by
  classical
  obtain ⟨A,B,hc,h⟩ := get_families (L ++ leaves s).toFinset
    (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates (L ++ leaves s).toFinset {p | table 21407937 p = true} :=
    fun p q hpq => sepB v vs perm p q (fun u hu => hpq u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses 21407937 false) := forces_hits h hs false
  have ac : hits B (clauses 21407937 true) := forces_hits h hs true
  have aa := min_four ar sr fr
  have bb := min_four ac sc fc
  have pc : (L ++ leaves s).toFinset.card ≤ (L ++ leaves s).length := List.toFinset_card_le _
  obtain ⟨r,hr,er,_⟩ := pick_small ar sr fr (by omega)
  obtain ⟨c,hc',ec,_⟩ := pick_small ac sc fc (by omega)
  refine ⟨r, hr, c, hc', by omega, ?_⟩
  rw [er, ec]
  exact h

def selM (l : List M) (w : Nat) : List M := (l.zipIdx.filter fun x => w.testBit x.2).map Prod.fst
def tagL (lr lc : List M) : List (Bool × M) := lr.map (fun m => (false,m)) ++ lc.map (fun m => (true,m))

def subsR : List (List M) := [[],[3],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13],[3,13],[20],[3,20],[13,20],[3,13,20],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24],[14],[3,14],[14,20],[3,14,20],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24],[5],[10],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[5,22],[10,22],[5,10,22],[5,25],[10,25],[5,10,25],[5,22,25],[10,22,25],[5,10,22,25],[11],[5,11],[18],[5,18],[11,18],[5,11,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,22],[5,11,22],[5,24],[11,24],[5,11,24],[5,22,24],[11,22,24],[5,11,22,24],[5,14],[14,18],[5,14,18],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,19],[5,14,19],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[6],[9],[6,9],[6,19],[9,19],[6,9,19],[6,28],[9,28],[6,9,28],[6,19,28],[9,19,28],[6,9,19,28],[6,11],[17],[6,17],[11,17],[6,11,17],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28],[6,21],[11,21],[6,11,21],[6,24],[6,11,24],[6,21,24],[11,21,24],[6,11,21,24],[6,13],[13,17],[6,13,17],[6,26],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,13,24],[6,19,24],[13,19,24],[6,13,19,24],[7],[7,9],[7,18],[9,18],[7,9,18],[7,28],[7,9,28],[7,18,28],[9,18,28],[7,9,18,28],[7,20],[9,20],[7,9,20],[7,26],[9,26],[7,9,26],[7,20,26],[9,20,26],[7,9,20,26],[7,10],[7,17],[10,17],[7,10,17],[7,10,28],[7,17,28],[10,17,28],[7,10,17,28],[10,20],[7,10,20],[7,25],[7,10,25],[7,20,25],[10,20,25],[7,10,20,25],[7,12],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[12,18],[7,12,18],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[9,14],[9,14,18],[9,14,20],[18,20],[9,18,20],[14,18,20],[9,14,18,20],[9,21],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[19,20],[9,19,20],[14,19,20],[9,14,19,20],[10,13],[10,13,17],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22],[10,13,19],[10,13,20],[10,19,20],[13,19,20],[10,13,19,20],[13,25],[10,13,25],[13,22,25],[10,13,22,25],[11,12],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,18],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21],[11,25],[11,12,25],[11,22,25],[11,12,22,25],[11,13],[11,13,22],[11,13,24],[11,13,22,24],[6,18],[6,9,18],[6,18,28],[6,9,18,28],[6,20],[6,9,20],[6,9,26],[6,20,26],[6,9,20,26],[6,9,21],[6,21,26],[9,21,26],[6,9,21,26]]
def subsC : List (List M) := [[],[3],[9],[3,9],[14],[3,14],[9,14],[3,9,14],[20],[3,20],[9,20],[3,9,20],[14,20],[3,14,20],[9,14,20],[3,9,14,20],[12],[3,12],[21],[3,21],[12,21],[3,12,21],[26],[3,26],[12,26],[3,12,26],[21,26],[3,21,26],[12,21,26],[3,12,21,26],[22],[3,22],[12,22],[3,12,22],[25],[3,25],[12,25],[3,12,25],[22,25],[3,22,25],[12,22,25],[3,12,22,25],[13],[3,13],[13,20],[3,13,20],[13,26],[3,13,26],[20,26],[3,20,26],[13,20,26],[3,13,20,26],[13,22],[3,13,22],[24],[3,24],[13,24],[3,13,24],[22,24],[3,22,24],[13,22,24],[3,13,22,24],[14,25],[3,14,25],[20,25],[3,20,25],[14,20,25],[3,14,20,25],[14,21],[3,14,21],[14,24],[3,14,24],[21,24],[3,21,24],[14,21,24],[3,14,21,24],[5],[10],[5,10],[19],[5,19],[10,19],[5,10,19],[28],[5,28],[10,28],[5,10,28],[19,28],[5,19,28],[10,19,28],[5,10,19,28],[5,22],[10,22],[5,10,22],[5,25],[10,25],[5,10,25],[5,22,25],[10,22,25],[5,10,22,25],[11],[5,11],[18],[5,18],[11,18],[5,11,18],[11,28],[5,11,28],[18,28],[5,18,28],[11,18,28],[5,11,18,28],[11,22],[5,11,22],[5,24],[11,24],[5,11,24],[5,22,24],[11,22,24],[5,11,22,24],[22,28],[5,22,28],[11,22,28],[5,11,22,28],[5,14],[14,18],[5,14,18],[5,14,25],[18,25],[5,18,25],[14,18,25],[5,14,18,25],[14,19],[5,14,19],[5,14,24],[19,24],[5,19,24],[14,19,24],[5,14,19,24],[6],[6,9],[6,19],[9,19],[6,9,19],[6,28],[9,28],[6,9,28],[6,19,28],[9,19,28],[6,9,19,28],[6,21],[9,21],[6,9,21],[6,26],[9,26],[6,9,26],[6,21,26],[9,21,26],[6,9,21,26],[6,11],[17],[6,17],[11,17],[6,11,17],[6,11,28],[17,28],[6,17,28],[11,17,28],[6,11,17,28],[11,21],[6,11,21],[6,24],[6,11,24],[6,21,24],[11,21,24],[6,11,21,24],[21,28],[6,21,28],[11,21,28],[6,11,21,28],[6,13],[13,17],[6,13,17],[6,13,26],[17,26],[6,17,26],[13,17,26],[6,13,17,26],[13,19],[6,13,19],[6,13,24],[6,19,24],[13,19,24],[6,13,19,24],[7],[7,9],[7,18],[9,18],[7,9,18],[7,28],[7,9,28],[7,18,28],[9,18,28],[7,9,18,28],[7,20],[7,9,20],[7,26],[7,9,26],[7,20,26],[9,20,26],[7,9,20,26],[7,10],[7,17],[10,17],[7,10,17],[7,10,28],[7,17,28],[10,17,28],[7,10,17,28],[10,20],[7,10,20],[7,25],[7,10,25],[7,20,25],[10,20,25],[7,10,20,25],[7,12],[12,17],[7,12,17],[7,12,26],[7,17,26],[12,17,26],[7,12,17,26],[12,18],[7,12,18],[7,12,25],[7,18,25],[12,18,25],[7,12,18,25],[9,14,18],[9,14,21],[18,21],[9,18,21],[14,18,21],[9,14,18,21],[9,14,19],[19,20],[9,19,20],[14,19,20],[9,14,19,20],[10,13],[10,13,17],[10,13,22],[17,22],[10,17,22],[13,17,22],[10,13,17,22],[11,12],[11,12,17],[11,12,22],[11,17,22],[12,17,22],[11,12,17,22],[11,12,18],[11,12,21],[11,18,21],[12,18,21],[11,12,18,21],[21,22],[11,21,22],[12,21,22],[11,12,21,22],[3,10],[3,10,13],[3,10,20],[10,13,20],[3,10,13,20],[9,10],[7,9,10],[9,10,20],[7,9,10,20],[10,13,19],[10,19,20],[13,19,20],[10,13,19,20]]

def TN : Nat := 50402065960319612450640505299986008486627323533188827144912090673172977510604054262039336093376759433563035800783278549174509081859362374606043656488981296715093827505554034881986890913598
def TNt : Nat := 2647416826460466881169359368882962877919290250810240099406667253864467388423676842088347868863266579969319904407362940495877274596453542891580585105290921758845827250796489403793408

def sepTab : List Nat := [0, 42535256567947529710887724961006354400, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 0, 0, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 0]
def sepTabT : List Nat := [0, 128634986468932118797823921835336752130392394550111332560848598776614758112902011657985363089849571334824454512553667967940729631522542280141804382399633536454695244510990287503360000, 4116319567005827801530365498730776068172556625603562641947155160851672259612864373055531618875186282714382544401663886438321638751956452070595158925496143231898069219276470500989076448, 4244954553474759920328189420566112820302949020153673974508003759628287017725766384713516981965035854049206998914215882889519189962955091197801257641916600901292202555253528261310808064, 131722226144186489648971695959384834181521812019314004542308965147253512307538855115541270190292967359492724920400589451918363146683958150811984864411597080855151233312441294633507519488, 131850861130655421767769519881220170933652204413864115874869813746030127065651686028740040961963175335429729534580668152555002173194391703693637193380708751530401164353769483421509222400, 135838545711192317450502061458115610249694368644917567184256120308105184567149444337901934883739622589476872574161342750610015582944590113524754208151777703977067012917962245849202327520, 135967180697661249569299885379950947001824761039467678516816968906881799325262275251100705655409830565413877188341419779729911431034499763253470831454910198785256382050756502110022402048, 4215111236613967668767094270700314693709601195683502836548192691907738812317583029152544122709761693490007297310822084245657107599483833953039707693919487565654943641198896704200226340864, 4215239871600436600885892094622150030461728563884054701258780710483541660792080025704947459627568998229188510912424587361021049771956962732152044110778976188247725924172804844264722792448, 4219227556180973496568624636199045469777676978101162507287009286333429963501486918829450904079595445143806132562047358188127004925439931468343327189388608685043569794177894085925274616800, 4219356191167442428687422460120880806529804346301714371997597304909232811975983915381854240997402749882987346163649859631974203919492536344302727900582118131769291515243268293462589440000, 4346833462758154158416065966659699527888026233048612300190323713529855650200104939679781653291912954728441980836791178318986740344128574010315845394887430826463443947805201244336493165568, 4346962097744623090534863790581534864640153601249164164900911732105658498674601865133725775618300617872225374598061206467019380813480613800029692336333631486195021466575926582901487960064, 4350949782325159986217596332158430303956102015466271970929140307955546801384006554205993567736318175329510581197375541673709968467593347036261639075171236425742087811170443106776247173088, 4351078417311628918336394156080265640708229383666823835639728326531349649858503479659937690062705838473293974958645568150225865758524862922822550310951457909606604768032634512814060339200, 3171097245905449881782214169739954608906234981371647573031835456168990597476192304017900778298179027447912701203842595321476046308030315849936404480000, 3171100270099448128404186999762928375189850957929361436068537642596542028169434831209352821736879034103631931772402238214580036516701747709225088319488, 3171194020113393773685344730475115129981946231218491190206305421850636379658200408315335331147850203037323632409296750214204929652319447916004137501664, 3171197044307392020307317560498088896265562207776205053243007608278187810351442933835270631408129685789889927272190413931441859299082345842765639712768, 3174194020559654422682392113265091283254370033679008168559055828429951214390814437130525663631982570249851409706302374560252338919027546965357395737600, 3174197044753652669304364943288065049537985939138262817004338373262104825243724489354646405367561487916172150799448729490495124363495796023146577920000, 3174290794767598314585522674000251804330079008375156918808097263058866761682181630840213547279162421349904515096571213932871239973702923512139834490848, 3174293818961596561207495504023225570613694913834411567253379807891020372535091681392817545836320815113072320484051589687246964856262638637401835044864, 76881892280943144080921333860097424481618558500244385733851683128311008934213945489062676706984695906030757838848, 76881963379402358672340975455495244321951035139092430615393296020862434115250677371222994503385524915096434769920, 76884167431638011006349864912827659370450272853710514270726999780954964476211725357948288135033548883322550060000, 76884238530097225597769506508225479210782747821041815973848088770353453951582478064241545369525843959861045362688, 1809196234280540665616007836713870273230070907792318391275790266954508401664, 1809197905797283844036531739866805978853514827091431423473436474520683675648, 42535256567947529710887724961006354400, 0, 0, 4491439935127696590931722929625177389787101906641660901045902308701783765605692568221627271483615097673170911933305183948721435866825794430466758901674742954763529662957076858758234112000, 8982879870255393181863208084414173085082203201014791647202678306714724503566027880732041563846672068170072910515365054234911872761701671268451580212348650460531919621847983015256746166338, 13474319805383089772794812126610630263821172625953455031180909789621961523505159817316329805980569602140558451039808027182369501205323636655261272315761242478833916357590948324012724322304, 17965759740510770406927272229213392951987760880385229981742517300369848486827118746373246752732577201806629315045513973764031018688878264764652197734664307154002662347037233850268053016708, 22457199675638463008659090286499025583647814141200316744472967174712101888794095093330337541266657335400701785918159876921708260132383047210121750497060828589230056141828165314714408058880, 26948639610766155610390195019290285616901375132634789628700181677587993183616842344862766112158314420952035403048055911318456915243009903874700287823470487960090648257995286270878123497670, 31440079545893848212121894189147198037513295911746878874362960726135699839917258060182517871342676990843422502511839603474870349263310857276512773787604858458856509125572106185322222583808, 35931518410178877187894500350541807071687281797943020002171064445528223716979940606812998391919847740971341574496451223410734743428949116700269897135102058107967511781777953026860556493064, 40422958211451236836381312894327644864241795495979700183573124489868875986070787171319425571541513208249106527108788963827081662545881145545555340268704615735571561528957118558600941273088, 44914398012723596484866936563960919154475325267523682762857840101965647068518532800687741294998890706617662685586872280384102407969007240421540690121334284683437147622954833776035768904010, 49405837813995956133353630220318036735981706483857365427192229320511752591942818733556829445270838610192742266790347809799185519662735440223169066456674691374579664442919887757773897728000, 53897277615268267911442892057908243330840453756095359377440890183179974921307428315552780429116368044340645704748598332343544709059233455189095940075502160318941046457569603990506604736908, 58388717416540623570729799729354536365267918808305465420527497793161096826759558658794671125788498547539312216300276791968847433752844472049384177069826496427008960336582624127935110447104, 62880157217812979230015042976990074993459908276910790137882651910120818466069716227185001127774476160962299993326196272636426397391721546751963242938191917239966748587856554145035141462478, 67371597019085334889301831761007647816839240847417898663901588694307393625855285938789552795096889100458281133469012521260465314662128734568594413134254102411573129539655462732461391216640, 2141685454906318946328984703838909811872054055519895983241034654951946146777006420241178165189559506260476547209408370947228162702000519957764987421834346272832646209219492368106000, 2275540795837963880474486014767296259452501283498691872061048611239327449595806170447444982346591186884934640603033070386452292606140194566442982647497863790791994115502100403191808, 2409396136769606674646518380385532739792231646428142198327263648181067907800040910720503781692980718834475470462601648477260760559933750926150032931250899521149045291858357046037074, 2543251477701251489904590971102871054890975876889870416321483057722782649987203321897420881286309714087524701645225084109061686635029768468029766005977955506181179086590962825166848, 2677106738848900585464723434337486483272035618356843801576106050932995212480146830036867033875088771730602219840472868007228219677731801771160982732554582472348978885608058410128020, 2810962075791345614737885200507745882206656272197324237961760476856737799077682043760184316068041353913999653953306523252029028569886479173699699736698563854440160646496354566144000, 2944817412733788028487919830463940822243447977264845002732838464355340669220938798311771715529485317482088319976985659561053247503506629249422485772316691786954488037652276412373718, 3078672749676232938873652876423152088696365633588257768292698343533416695186836673005739280158735214294076891878818050998430852566617649585162940625524211636118455686990570312433664, 95740800570234013184708119060037960422144270651425692841349571364318375710703604520662180774909938933636215459726827441374791058630390499610465385528081885118708643443532568, 99730000593993675156039272919409802669403422697981345666140437821133460260818009388188817049575076059586307784649301677513345551923300422650801743566125455113664233629286400, 103719197526680551800252447828226703884166000963861644533426665689654552902522162508063078235684512912892147193048638395685177108811549428695996876492617613099081426587708250, 107708397431552785051372553555116843133908085339591502811471865585838000113607217658026011824978241176631238254163689427994687945037661089585396772997733968982487014517506048, 3328847904958513861142515709094374745778198046140048120798983882655783757332449272715195271239402448735733768904424246514288992230716242592599926972212210587480781724, 3447735227385086887953241724767495582372319339434475348539577702669415212665011829891419347706071750016461819819550816010375762875535059414502102376061771865787465728, 106293638021321755687324396231076704501252318438820037817325397894385001145509147332395541699983079372288702474160980027617332119639630751810261988723949272030, 0]

def rowsT : List Nat := [0, 6, 7, 11, 13, 15, 17, 18, 22, 24]
def rowsN : List Nat := [1, 2, 3, 4, 5, 8, 9, 10, 12, 14, 16, 19, 20, 21, 23]

def factsS : List (Nat × Nat × Nat) := [(264320, 69888, 6), (16908289, 1572868, 5), (16785409, 8389632, 4), (4196352, 2101248, 4), (262208, 65792, 4), (16777281, 3146280, 5), (16779392, 4608, 4), (21407937, 2709022, 7), (8321, 4136, 5), (16812032, 1130496, 6), (262145, 66568, 4), (17039360, 8912896, 4), (133121, 66564, 5), (16777280, 8454656, 4), (41024, 1280, 4), (16818176, 8913920, 6), (17039361, 1048584, 4), (16916480, 528384, 4), (17039424, 8454656, 6), (34816, 1130496, 4), (4194368, 2097412, 4), (17039424, 66048, 4), (262209, 65576, 5), (16779392, 2101760, 5), (16785409, 1040, 4), (20979905, 11552516, 7), (4456448, 8454148, 4), (403457, 69640, 5), (16779264, 2625536, 4), (21407937, 12146494, 10), (8320, 4352, 4), (16810112, 524320, 4), (16916480, 8916992, 6), (4202560, 2101504, 5), (8256, 82176, 4), (16809984, 1130496, 4), (16812032, 1114112, 4), (16777344, 2101760, 4), (16779265, 2098192, 5), (17080321, 525320, 5), (17039360, 2621696, 4), (16916481, 9441800, 5), (17041408, 8454144, 4), (16779264, 2622464, 4), (16785472, 16640, 4), (34944, 69664, 5), (41024, 66816, 5), (20973697, 1053192, 5), (4456449, 9502732, 5), (16908352, 2687492, 5), (17170561, 525572, 5), (16810048, 3227680, 5), (16916544, 11011328, 5), (16785472, 2097408, 4), (139329, 2101544, 5), (17041408, 81920, 4), (17041408, 8470528, 5), (16910336, 1658880, 5), (17178752, 528640, 5), (16785536, 8393216, 5), (16785472, 2113792, 5), (17039425, 3162152, 5), (139264, 8458240, 4), (17039488, 8917760, 5), (16785473, 3670056, 5), (8256, 2113792, 4), (17041408, 2621440, 4), (395393, 1114372, 5), (16785409, 9962504, 5), (17039361, 1572872, 5), (21397633, 2709022, 5), (17082368, 8455168, 5), (17080384, 12125952, 7), (17041409, 3671044, 5), (16785409, 1064968, 5), (21375040, 11079936, 7), (21366785, 12141572, 7), (17213569, 1660164, 7), (41088, 529696, 5), (16785473, 66864, 5), (16943232, 8917024, 5), (16810048, 8978976, 5), (17039488, 8913668, 5)]

def cidx (p : Cell) : Nat := 5*p.1.val+p.2.val
def sepAt (tab : List Nat) (ax : Bool) (m : M) : Nat := tab.getD ((if ax then 32 else 0) + m.val) 0
def SL (tab : List Nat) (ax : Bool) (l : List M) : Nat := l.foldl (fun acc m => acc ||| sepAt tab ax m) 0
def rowHit (U r : Nat) : Bool := ((2 ^ 25 - 1) <<< (25 * r)) &&& U != 0
def proj (rs : List Nat) (U : Nat) : Nat := rs.foldl (fun acc r => if rowHit U r then acc ||| 2 ^ r else acc) 0
def fastCore (n P Q : Nat) : Bool :=
  factsS.any fun f => decide (9 ≤ f.2.2 + n) && (f.1 &&& P == f.1) && (f.2.1 &&& Q == f.2.1)
def fastOK (lr lc : List M) : Bool :=
  fastCore (lr.length + lc.length) (proj rowsT (TN ^^^ (TN &&& (SL sepTab false lr ||| SL sepTab true lc))))
    (proj rowsN (TNt ^^^ (TNt &&& (SL sepTabT false lr ||| SL sepTabT true lc))))
def sharedG (lr : List M) : Bool := subsC.all fun lc => decide (5 < lr.length + lc.length) || fastOK lr lc
def specOK : Bool := allCells.all fun p => allCells.all fun q =>
  (TN.testBit (25 * cidx p + cidx q) == (table 21407937 p && !table 21407937 q)) &&
  (TNt.testBit (25 * cidx q + cidx p) == (table 21407937 p && !table 21407937 q)) &&
  ([false, true].all fun ax => (List.finRange 32).all fun m =>
    ((sepAt sepTab ax m).testBit (25 * cidx p + cidx q) ==
      (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1))) &&
    ((sepAt sepTabT ax m).testBit (25 * cidx q + cidx p) ==
      (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1))))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem asm_specOK : specOK = true := by decide +kernel

theorem asm_mem_allCells (p : Cell) : p ∈ allCells := by
  obtain ⟨i, j⟩ := p
  simp [allCells]

theorem asm_spec (p q : Cell) :
    TN.testBit (25 * cidx p + cidx q) = (table 21407937 p && !table 21407937 q) ∧
    TNt.testBit (25 * cidx q + cidx p) = (table 21407937 p && !table 21407937 q) ∧
    ∀ (ax : Bool) (m : M),
      (sepAt sepTab ax m).testBit (25 * cidx p + cidx q) =
        (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1)) ∧
      (sepAt sepTabT ax m).testBit (25 * cidx q + cidx p) =
        (bit m (if ax then p.2 else p.1) && !bit m (if ax then q.2 else q.1)) := by
  have h := asm_specOK
  unfold specOK at h
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h p (asm_mem_allCells p)) q (asm_mem_allCells q)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨h2.1.1, h2.1.2, fun ax m => ?_⟩
  have h3 := List.all_eq_true.mp h2.2 ax (by cases ax <;> simp)
  have h4 := List.all_eq_true.mp h3 m (List.mem_finRange m)
  simp only [Bool.and_eq_true, beq_iff_eq] at h4
  exact h4

theorem asm_SL_fold (tab : List Nat) (ax : Bool) (i : Nat) : ∀ (l : List M) (a : Nat),
    (l.foldl (fun acc m => acc ||| sepAt tab ax m) a).testBit i =
      (a.testBit i || l.any fun m => (sepAt tab ax m).testBit i) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons m l ih =>
    intro a
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Bool.or_assoc]

theorem asm_SL (tab : List Nat) (ax : Bool) (l : List M) (i : Nat) :
    (SL tab ax l).testBit i = l.any fun m => (sepAt tab ax m).testBit i := by
  unfold SL
  rw [asm_SL_fold]
  simp

theorem asm_rowHit (U r : Nat) (h : rowHit U r = true) : ∃ j, j < 25 ∧ U.testBit (25 * r + j) = true := by
  unfold rowHit at h
  have hne : (2 ^ 25 - 1) <<< (25 * r) &&& U ≠ 0 := by simpa using h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := hi
  refine ⟨i - 25 * r, h2, ?_⟩
  rw [Nat.add_sub_cancel' h1]
  exact h3

theorem asm_cellOf : ∀ j : Fin 25, ∃ q : Cell, cidx q = j.val := by decide +kernel

theorem asm_proj_fold (g : Nat → Bool) (n : Nat) : ∀ (l : List Nat) (a : Nat),
    (l.foldl (fun acc r => if g r then acc ||| 2 ^ r else acc) a).testBit n =
      (a.testBit n || l.any fun r => g r && decide (r = n)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hb : g b = true
    · rw [if_pos hb, Nat.testBit_or, Nat.testBit_two_pow]
      simp only [List.any_cons, hb, Bool.true_and, Bool.or_assoc]
    · rw [if_neg hb]
      simp only [List.any_cons]
      simp [Bool.eq_false_iff.mpr hb]

theorem asm_proj (rs : List Nat) (U : Nat) (p : Cell) (h : p ∈ cs (proj rs U)) :
    ∃ q : Cell, U.testBit (25 * cidx p + cidx q) = true := by
  have h1 : (proj rs U).testBit (cidx p) = true := h
  unfold proj at h1
  rw [asm_proj_fold] at h1
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨r, -, hr, e⟩ := h1
  subst e
  obtain ⟨j, hj, hb⟩ := asm_rowHit U _ hr
  obtain ⟨q, hq⟩ := asm_cellOf ⟨j, hj⟩
  exact ⟨q, by rw [hq]; exact hb⟩

theorem asm_xa (A X i : Nat) : (A ^^^ (A &&& X)).testBit i = (A.testBit i && !X.testBit i) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases A.testBit i <;> cases X.testBit i <;> rfl

theorem asm_sepBy (lr lc : List M) (p q : Cell) : sepBy (tagL lr lc) p q =
    (lr.any (fun m => bit m p.1 && !bit m q.1) || lc.any (fun m => bit m p.2 && !bit m q.2)) := by
  unfold sepBy tagL
  rw [List.any_append, List.any_map, List.any_map]
  rfl

theorem asm_unsepP (rs : List Nat) (lr lc : List M) (p : Cell)
    (h : p ∈ cs (proj rs (TN ^^^ (TN &&& (SL sepTab false lr ||| SL sepTab true lc))))) :
    p ∈ cs (unsepP (tagL lr lc)) := by
  obtain ⟨q, hq⟩ := asm_proj _ _ p h
  obtain ⟨e1, -, e3⟩ := asm_spec p q
  rw [asm_xa, Nat.testBit_or, asm_SL, asm_SL, e1] at hq
  simp only [fun ax m => (e3 ax m).1] at hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.false_eq_true, if_false,
    if_true] at hq
  show (unsepP (tagL lr lc)).testBit (5*p.1.val+p.2.val) = true
  unfold unsepP
  rw [shd_cellsMask]
  simp only [Bool.and_eq_true]
  refine ⟨hq.1.1, List.any_eq_true.mpr ⟨q, asm_mem_allCells q, ?_⟩⟩
  rw [asm_sepBy]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨hq.1.2, hq.2⟩

theorem asm_unsepQ (rs : List Nat) (lr lc : List M) (q : Cell)
    (h : q ∈ cs (proj rs (TNt ^^^ (TNt &&& (SL sepTabT false lr ||| SL sepTabT true lc))))) :
    q ∈ cs (unsepQ (tagL lr lc)) := by
  obtain ⟨p, hp⟩ := asm_proj _ _ q h
  obtain ⟨-, e2, e3⟩ := asm_spec p q
  rw [asm_xa, Nat.testBit_or, asm_SL, asm_SL, e2] at hp
  simp only [fun ax m => (e3 ax m).2] at hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.false_eq_true, if_false,
    if_true] at hp
  show (unsepQ (tagL lr lc)).testBit (5*q.1.val+q.2.val) = true
  unfold unsepQ
  rw [shd_cellsMask]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨hp.1.2, List.any_eq_true.mpr ⟨p, asm_mem_allCells p, ?_⟩⟩
  rw [asm_sepBy]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨hp.1.1, hp.2⟩

theorem asm_sub {A B : Nat} (h : A &&& B = A) (p : Cell) (hp : p ∈ cs A) : p ∈ cs B := by
  change A.testBit _ = true at hp
  change B.testBit _ = true
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hp
  exact hp.2

theorem asm_fast_sound (hF : ∀ f ∈ factsS, LB f.1 f.2.1 f.2.2) (lr lc : List M) (h : fastOK lr lc = true) :
    LB (unsepP (tagL lr lc)) (unsepQ (tagL lr lc)) (9 - (lr.length + lc.length)) := by
  unfold fastOK fastCore at h
  obtain ⟨f, hf, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hb, hP⟩, hQ⟩ := hc
  intro z fz h1 h2
  have := hF f hf z fz (fun p hp => h1 (asm_unsepP _ lr lc p (asm_sub hP p hp)))
    (fun q hq => h2 q (asm_unsepQ _ lr lc q (asm_sub hQ q hq)))
  omega

theorem asm_all_split {α : Type} (g : α → Bool) (l : List α) (n : Nat) (h1 : (l.take n).all g = true)
    (h2 : (l.drop n).all g = true) : l.all g = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_factsS_le : factsS.all (fun f => decide (f.2.2 ≤ F9.lookF F9.factsF f.1 f.2.1)) = true := by
  decide +kernel

theorem asm_factsS_ok : ∀ f ∈ factsS, LB f.1 f.2.1 f.2.2 := by
  intro f hf
  have h := of_decide_eq_true (List.all_eq_true.mp asm_factsS_le f hf)
  intro z fz h1 h2
  exact le_trans h (F9.lookF_sound F9.factsF F9.factsF_ok f.1 f.2.1 z fz h1 h2)

def sharedOK : Bool :=
  (rows.all fun r => (List.range 16).all fun w => subsR.contains (selM r w)) &&
  (cols.all fun c => (List.range 16).all fun w => subsC.contains (selM c w)) &&
  (subsR.all fun lr => subsC.all fun lc =>
    decide (5 < lr.length + lc.length) || fastOK lr lc)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c1 : (rows.all fun r => (List.range 16).all fun w => subsR.contains (selM r w)) = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c2 : (cols.all fun c => (List.range 16).all fun w => subsC.contains (selM c w)) = true := by
  decide +kernel

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 200000 in
theorem asm_c3 : (subsR.all fun lr => subsC.all fun lc =>
    decide (5 < lr.length + lc.length) || fastOK lr lc) = true := by
  show subsR.all sharedG = true
  have c0 : (subsR.take 24).all sharedG = true := by decide +kernel
  have c1 : ((subsR.drop 24).take 24).all sharedG = true := by decide +kernel
  have c2 : (((subsR.drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c3 : ((((subsR.drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c4 : (((((subsR.drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c5 : ((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c6 : (((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c7 : ((((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c8 : (((((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c9 : ((((((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c10 : (((((((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).take 24).all sharedG = true := by decide +kernel
  have c11 : (((((((((((subsR.drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).drop 24).all sharedG = true := by decide +kernel
  exact asm_all_split _ _ 24 c0 (asm_all_split _ _ 24 c1 (asm_all_split _ _ 24 c2 (asm_all_split _ _ 24 c3 (asm_all_split _ _ 24 c4 (asm_all_split _ _ 24 c5 (asm_all_split _ _ 24 c6 (asm_all_split _ _ 24 c7 (asm_all_split _ _ 24 c8 (asm_all_split _ _ 24 c9 (asm_all_split _ _ 24 c10 (c11)))))))))))

theorem sharedOK_true : sharedOK = true := by
  have h1 := asm_c1
  have h2 := asm_c2
  have h3 := asm_c3
  unfold sharedOK
  rw [h1, h2, h3]
  rfl

theorem shd_leaves_pos (z : Tr) : 1 ≤ (leaves z).length := by
  induction z with
  | leaf a => simp [leaves]
  | node op a b ia ib =>
    change 1 ≤ (leaves a ++ leaves b).length
    simp only [List.length_append]
    omega

theorem shd_LB_max {P Q a b : Nat} (ha : LB P Q a) (hb : LB P Q b) : LB P Q (max a b) := by
  intro z f h1 h2
  have := ha z f h1 h2
  have := hb z f h1 h2
  omega

theorem shd_LB_mono {P Q P' Q' k : Nat} (h : LB P Q k) (hP : cs P ⊆ cs P') (hQ : cs Q ⊆ cs Q') :
    LB P' Q' k :=
  fun z f h1 h2 => h z f (hP.trans h1) (fun q hq => h2 q (hQ hq))

theorem shd_rowsD : rows.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true := by
  decide +kernel

theorem shd_colsD : cols.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true := by
  decide +kernel

theorem shd_famOK {fam : List (List M)} (hD : fam.all (fun r => decide (r.length = 4) && decide r.Nodup &&
    r.all (fun m => decide (0 < m.val) && decide (m.val < 31))) = true) (r : List M) (hr : r ∈ fam) :
    r.length = 4 ∧ r.Nodup ∧ ∀ m ∈ r, 0 < m.val ∧ m.val < 31 := by
  have h := List.all_eq_true.mp hD r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem shd_rcD : ∀ m : M, 0 < m.val → m.val < 31 → ∃ i : Fin 5, bit m i ≠ bit m 0 := by
  decide +kernel

theorem shd_rc (m m' : M) (h0 : 0 < m.val) (h1 : m.val < 31) (e : den false m = den true m') : False := by
  obtain ⟨i, hne⟩ := shd_rcD m h0 h1
  have hi := congrArg (fun S : Tab => (i, (0 : Fin 5)) ∈ S) e
  have h0' := congrArg (fun S : Tab => ((0 : Fin 5), (0 : Fin 5)) ∈ S) e
  simp only [den, Set.mem_setOf_eq, Bool.false_eq_true, if_false, if_true] at hi h0'
  apply hne
  rw [Bool.eq_iff_iff.mpr (Iff.of_eq hi), Bool.eq_iff_iff.mpr (Iff.of_eq h0')]

theorem shd_sel4 (r : List M) (hr : r.length = 4) (P : M → Bool) :
    ∃ w ∈ List.range 16, selM r w = r.filter P := by
  match r, hr with
  | [a,b,c,d], _ =>
    cases ha : P a <;> cases hb : P b <;> cases hc : P c <;> cases hd : P d
    · exact ⟨0, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨8, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨4, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨12, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨2, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨10, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨6, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨14, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨1, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨9, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨5, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨13, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨3, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨11, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨7, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩
    · exact ⟨15, by decide, by simp (config := {decide := true}) [selM, List.zipIdx, List.filter_cons, ha, hb, hc, hd]⟩

theorem shared_k3 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k3 : 3 ≤ (leaves s).length) (k7 : (leaves s).length ≤ 7) :
    False := by
  classical
  obtain ⟨r, hr, c, hc, len8, cov⟩ := shared_family t s H L v vs perm hL f nd sz
  have r4 := shd_famOK shd_rowsD r hr
  have c4 := shd_famOK shd_colsD c hc
  obtain ⟨wr, hwr, er⟩ := shd_sel4 r r4.1 (fun m => decide (den false m ∈ L))
  obtain ⟨wc, hwc, ec⟩ := shd_sel4 c c4.1 (fun m => decide (den true m ∈ L))
  have hok := sharedOK_true
  unfold sharedOK at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hR, hC⟩, hP⟩ := hok
  have mr : r.filter (fun m => decide (den false m ∈ L)) ∈ subsR := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hR r hr) wr hwr
    rw [er] at this
    simpa using this
  have mc : c.filter (fun m => decide (den true m ∈ L)) ∈ subsC := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hC c hc) wc hwc
    rw [ec] at this
    simpa using this
  generalize hlr : r.filter (fun m => decide (den false m ∈ L)) = lr at mr
  generalize hlc : c.filter (fun m => decide (den true m ∈ L)) = lc at mc
  have hcond := List.all_eq_true.mp (List.all_eq_true.mp hP lr mr) lc mc
  have memr : ∀ m, m ∈ lr ↔ m ∈ r ∧ den false m ∈ L := by
    intro m; rw [← hlr, List.mem_filter, decide_eq_true_iff]
  have memc : ∀ m, m ∈ lc ↔ m ∈ c ∧ den true m ∈ L := by
    intro m; rw [← hlc, List.mem_filter, decide_eq_true_iff]
  have hLm : ∀ u ∈ L, ∃ x ∈ tagL lr lc, u = den x.1 x.2 := by
    intro u hu
    rcases cov u (List.mem_toFinset.mpr (List.mem_append_left _ hu)) with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · refine ⟨(false, m), ?_, e⟩
      apply List.mem_append_left
      apply List.mem_map.mpr
      refine ⟨m, (memr m).mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
      rw [← e]; exact hu
    · refine ⟨(true, m), ?_, e⟩
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨m, (memc m).mpr ⟨List.mem_toFinset.mp hm, ?_⟩, rfl⟩
      rw [← e]; exact hu
  have cnt : lr.length + lc.length ≤ L.length := by
    have injr : Function.Injective (den false) := fun a b h => den_eq_row h
    have injc : Function.Injective (den true) := fun a b h => den_eq_col h
    have ndr : lr.Nodup := by rw [← hlr]; exact List.Nodup.filter _ r4.2.1
    have ndc : lc.Nodup := by rw [← hlc]; exact List.Nodup.filter _ c4.2.1
    have nd2 : (lr.map (den false) ++ lc.map (den true)).Nodup := by
      refine List.nodup_append'.mpr ⟨ndr.map injr, ndc.map injc, ?_⟩
      intro u h1 h2
      obtain ⟨m, hm, e1⟩ := List.mem_map.mp h1
      obtain ⟨m', _, e2⟩ := List.mem_map.mp h2
      have hm0 := r4.2.2 m ((memr m).mp hm).1
      exact shd_rc m m' hm0.1 hm0.2 (e1.trans e2.symm)
    have sub : lr.map (den false) ++ lc.map (den true) ⊆ L := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
        rw [← e]; exact ((memr m).mp hm).2
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
        rw [← e]; exact ((memc m).mp hm).2
    have := (List.subperm_of_subset nd2 sub).length_le
    simpa using this
  have lenL : L.length + (leaves s).length = 8 := by simpa using len8
  have hlook : LB (unsepP (tagL lr lc)) (unsepQ (tagL lr lc)) (9 - (lr.length + lc.length)) := by
    rw [Bool.or_eq_true, decide_eq_true_iff] at hcond
    exact asm_fast_sound asm_factsS_ok lr lc (hcond.resolve_left (by omega))
  have hk := shared_rect t s H L (tagL lr lc) v vs perm hLm
    (fun u hu => f u (List.mem_append_right _ hu)) hlook
  omega

def memT (x : Bool × M) (p : Cell) : Bool := bit x.2 (if x.1 then p.2 else p.1)
def getF (r c : List M) (i : Nat) : Bool × M := (tagL r c).getD i (false, 0)
def cellOf (a b : Nat) : Cell := (Fin.ofNat 5 a, Fin.ofNat 5 b)

def forcedZ (r c : List M) (p q : Cell) (i a b : Nat) : Bool :=
  decide (i < 8) &&
  (if (getF r c i).1 then
    !table 21407937 (p.1, Fin.ofNat 5 a) && table 21407937 (q.1, Fin.ofNat 5 b) &&
    onlySep c p.2 (Fin.ofNat 5 a) (getF r c i).2 && onlySep c (Fin.ofNat 5 b) q.2 (getF r c i).2
  else
    !table 21407937 (Fin.ofNat 5 a, p.2) && table 21407937 (Fin.ofNat 5 b, q.2) &&
    onlySep r p.1 (Fin.ofNat 5 a) (getF r c i).2 && onlySep r (Fin.ofNat 5 b) q.1 (getF r c i).2)

def dg (w k : Nat) : Nat := w / 8 ^ k % 8

def zwValid (r c : List M) (w : Nat) : Bool :=
  table 21407937 (cellOf (dg w 1) (dg w 2)) && !table 21407937 (cellOf (dg w 3) (dg w 4)) &&
  !(dg w 5 == dg w 8) &&
  forcedZ r c (cellOf (dg w 1) (dg w 2)) (cellOf (dg w 3) (dg w 4)) (dg w 5) (dg w 6) (dg w 7) &&
  forcedZ r c (cellOf (dg w 1) (dg w 2)) (cellOf (dg w 3) (dg w 4)) (dg w 8) (dg w 9) (dg w 10)
def zwAvoid (i j w : Nat) : Bool :=
  dg w 0 == 0 && !(dg w 5 == i) && !(dg w 5 == j) && !(dg w 8 == i) && !(dg w 8 == j)
def restF (r c : List M) (i j : Nat) : List (Bool × M) :=
  (tagL r c).filter fun e => !(e == getF r c i) && !(e == getF r c j)
def hb (op : Bool) (x y : Bool × M) (p : Cell) : Bool :=
  if op then memT x p && memT y p else memT x p || memT y p
def onlyT (Lp : List (Bool × M)) (hf : Cell → Bool) (p p2 : Cell) (e : Bool × M) : Bool :=
  !(hf p && !hf p2) && Lp.all fun e' => !(memT e' p && !memT e' p2) || e' == e

def twOK (r c : List M) (i j : Nat) (op : Bool) (w o : Nat) : Bool :=
  table 21407937 (cellOf (dg w o) (dg w (o+1))) && !table 21407937 (cellOf (dg w (o+2)) (dg w (o+3))) &&
  !table 21407937 (cellOf (dg w (o+5)) (dg w (o+6))) && table 21407937 (cellOf (dg w (o+7)) (dg w (o+8))) &&
  !table 21407937 (cellOf (dg w (o+10)) (dg w (o+11))) && table 21407937 (cellOf (dg w (o+12)) (dg w (o+13))) &&
  decide (dg w (o+4) < 8) && decide (dg w (o+9) < 8) && !(dg w (o+4) == dg w (o+9)) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w o) (dg w (o+1)))
    (cellOf (dg w (o+5)) (dg w (o+6))) (getF r c (dg w (o+4))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w (o+7)) (dg w (o+8)))
    (cellOf (dg w (o+2)) (dg w (o+3))) (getF r c (dg w (o+4))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w o) (dg w (o+1)))
    (cellOf (dg w (o+10)) (dg w (o+11))) (getF r c (dg w (o+9))) &&
  onlyT (restF r c i j) (hb op (getF r c i) (getF r c j)) (cellOf (dg w (o+12)) (dg w (o+13)))
    (cellOf (dg w (o+2)) (dg w (o+3))) (getF r c (dg w (o+9)))

def rankE (r c : List M) (i j w : Nat) : Bool :=
  dg w 0 == 1 && dg w 1 == i && dg w 2 == j && decide (3 ≤ rk (unsepP (restF r c i j)) (unsepQ (restF r c i j)))

def tlE (r c : List M) (i j w : Nat) : Bool :=
  dg w 0 == 2 && dg w 1 == i && dg w 2 == j && twOK r c i j false w 3 && twOK r c i j true w 17
def k2fam (r c : List M) (E : List Nat) : Bool :=
  E.all (fun w => !(dg w 0 == 0) || zwValid r c w) &&
  (List.range 8).all fun i => (List.range 8).all fun j => (i == j || E.any (zwAvoid i j)) ||
    (E.any (rankE r c i j) || E.any (tlE r c i j))

theorem shd_zipOK_append {α β : Type} {f : α → β → Bool} : ∀ (a : List α) (b : List β) (a' : List α)
    (b' : List β), zipOK f a b = true → zipOK f a' b' = true → zipOK f (a ++ a') (b ++ b') = true
  | [], [], _, _, _, h => h
  | x :: a, y :: b, a', b', h, h' => by
    have hh : f x y = true ∧ zipOK f a b = true := by simpa only [zipOK, Bool.and_eq_true] using h
    show (f x y && zipOK f (a ++ a') (b ++ b')) = true
    rw [Bool.and_eq_true]
    exact ⟨hh.1, shd_zipOK_append a b a' b' hh.2 h'⟩
  | [], _ :: _, _, _, h, _ => by simp [zipOK] at h
  | _ :: _, [], _, _, h, _ => by simp [zipOK] at h

theorem shd_zip_chunks {α β : Type} {f : α → β → Bool} (n : Nat) (xs : List α) (ys : List β)
    (h1 : zipOK f (xs.take n) (ys.take n) = true) (h2 : zipOK f (xs.drop n) (ys.drop n) = true) :
    zipOK f xs ys = true := by
  rw [← List.take_append_drop n xs, ← List.take_append_drop n ys]
  exact shd_zipOK_append _ _ _ _ h1 h2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
def k2grid : List (List (List Nat)) :=
[[[3442353152,2317882880,1180795976],
 [2385129984,2317882880,1197573192],
 [1552237056,254285312,1180795976],
 [1418019328,220730880,1197573192],
 [1418019328,220730880,1180795976],
 [3475907584,2317882880,1164018760],
 [2385129984,2317882880,1164018760],
 [1447440896,2317882880,1164018760],
 [2625978880,3609728512,3848373320],
 [2357543424,622960712,1175192648],
 [2357543424,622960712,1175192648],
 [2357543424,622960712,1175192648],
 [2317882880,3612218880,3848373320],
 [1447440896,2317882880,1164018760],
 [1583784960,2317882880,1147241544],
 [2317882880,2657785344,1552008264],
 [2317882880,1147241544,4418734288],
 [2317882880,1147241544,4418734288],
 [2317882880,1147241544,4418734288],
 [2317882880,4669478912,1552008264],
 [2317882880,1147241544,373338192],
 [1552237056,220730880,1180795976],
 [1552237056,220730880,1197573192],
 [2760196608,237508096,1164018760],
 [2625978880,254285312,1164018760],
 [1686454784,237508096,1197573192],
 [1552237056,254285312,1180795976],
 [2317882880,2674529792,3848373320],
 [1583752192,2317882880,1164018760],
 [2776973824,4666693632,3831596104],
 [1686454784,237508096,1197573192],
 [1418019328,254285312,1180795976],
 [1418019328,237508096,1197573192],
 [2391097856,471965768,1158415432],
 [2625978880,220730880,1180795976],
 [2374320640,505520200,1141638216]],
[[3408929792,3442353152,2256619080],
 [2385129984,3408929792,3309377160],
 [1552269824,3476038656,1584563336],
 [1418052096,3341821000,622923912],
 [1418052096,2368739328,1517330512],
 [3408929792,3475907584,2239841864],
 [2385129984,3408929792,2239841864],
 [1447440896,3408929792,3313583688],
 [2626011648,4683995136,3850454600],
 [2357576192,3576701952,3342931592],
 [2357576192,1429218304,1517330512],
 [2357576192,1429218304,1517330512],
 [3408929792,3612218880,3850454600],
 [1447440896,3408929792,3313583688],
 [3408929792,1583784960,2223064648],
 [3408929792,2657785344,2625717832],
 [3408929792,2223064648,4418996432],
 [3408929792,2223064648,359702608],
 [3408929792,2223064648,359702608],
 [3408929792,4669478912,1517330512],
 [3408929792,1517330512,4668405840],
 [1552269824,3442484224,2269189768],
 [1552269824,1194337352,2252412552],
 [2760229376,1160782920,2269189768],
 [2626011648,1160782920,2252412552],
 [1686487552,4533000192,2235635336],
 [1552269824,3476038656,2235635336],
 [3408929792,2674529792,2776712776],
 [3408929792,1583752192,2239841864],
 [2777006592,4667217920,1517330512],
 [1686487552,4533000192,1601340552],
 [1418052096,4549777408,3309377160],
 [1418052096,4533000192,3846248072],
 [2391130624,471933000,3308266568],
 [2626011648,1177560136,2269189768],
 [2374353408,505487432,3291489352]],
[[1550103040,220730880,1180795976],
 [1415885312,237508096,1197573192],
 [3475907584,2301106176,1180795976],
 [1415885312,220730880,1197573192],
 [2368356864,2301106176,1180795976],
 [1550103040,254285312,1164018760],
 [1415885312,237508096,1164018760],
 [2355409408,505520200,1158415432],
 [2619872768,4685338624,3848373320],
 [2355409408,622960712,1175192648],
 [1430667776,2301106176,1180795976],
 [1430667776,2301106176,1180795976],
 [2623844864,3609728512,3848373320],
 [2355409408,505520200,1158415432],
 [1583784960,2301106176,1147241544],
 [3576174080,2655295488,1552008264],
 [237508096,1147241544,360793680],
 [237508096,1147241544,360793680],
 [237508096,1147241544,360793680],
 [2770867712,4668561408,1552008264],
 [220730880,4668569600,1147241544],
 [2623844864,220730880,1180795976],
 [1550103040,220730880,1197573192],
 [1684320768,237508096,1164018760],
 [1550103040,254285312,1164018760],
 [1684320768,237508096,1197573192],
 [2623844864,254285312,1180795976],
 [2674176512,3559396864,3848373320],
 [1583657472,203953664,1164018760],
 [2770867712,4668561408,3831596104],
 [237508096,1197573192,1417757264],
 [2405741056,606183496,1175192648],
 [237508096,606183496,1192264272],
 [1415885312,237508096,1164018760],
 [1550103040,220730880,1180795976],
 [1449439744,220730880,1147241544]],
[[1548005888,3441959936,2256619080],
 [1413788160,4532475904,3309377160],
 [1546134528,4551120896,1584563336],
 [1413788160,1192232008,622923912],
 [2368356864,2301106176,1181320352],
 [1548005888,3475514368,2239841864],
 [1413788160,2384992256,2239841864],
 [2353312256,505487432,1158677576],
 [3612218880,2301106176,3850454600],
 [2353312256,3576177664,3342931592],
 [1430667776,2301106176,3342931664],
 [1430667776,2301106176,3342931664],
 [2621747712,3609732096,3850454600],
 [2353312256,1445471232,3313583688],
 [3441959936,4802787328,2223064648],
 [2657785344,2301106176,2625717832],
 [1697129472,4534351872,2223064648],
 [1428694016,2386860032,2223064648],
 [1428694016,4534351872,2223064648],
 [2301106176,4669478912,4686219344],
 [1445471232,2370082816,1149878944],
 [2621747712,3441959936,2269189768],
 [1548005888,1192232008,2252412552],
 [1682223616,1158677576,2269189768],
 [1548005888,1158677576,2252412552],
 [1682223616,4532475904,2235635336],
 [2621747712,3475514368,2235635336],
 [2672079360,3559400448,2776712776],
 [1581560320,3425182720,2239841864],
 [2301106176,4669478912,3408732448],
 [1680352256,4534343680,1601340552],
 [2403643904,3559400448,3309377160],
 [1411916800,4534343680,3846248072],
 [1413788160,1158677576,639701128],
 [1548005888,1175454792,2269189768],
 [1447342592,1141900360,622923912]],
[[1550168576,3442484224,4821387400],
 [1415950848,238032384,4418734152],
 [3408929792,3475907584,4401956936],
 [1415950848,221255168,2254473352],
 [2368356864,3408929792,2254473288],
 [1550168576,3476038656,4804610184],
 [1415950848,238032384,2237696072],
 [2355474944,505454664,3308004424],
 [3408929792,3612218880,2657126472],
 [2355474944,3576701952,4399872072],
 [1430667776,3408929792,2254473288],
 [1430667776,3408929792,4399872072],
 [2623910400,3610256384,2774566984],
 [2355474944,1445995520,2237696072],
 [3408929792,1583784960,2218833992],
 [3408929792,2657785344,2623572040],
 [3408929792,2218833992,361578576],
 [3408929792,2220918856,361570384],
 [3408929792,4734361680,356664912],
 [3408929792,4669478912,2623572040],
 [3408929792,2220918856,378347600],
 [2623910400,3442484224,4399872072],
 [1550168576,221255168,2254473352],
 [1684386304,238032384,2271250568],
 [1550168576,254809600,2254473352],
 [1684386304,238032384,4418734152],
 [2623910400,3476038656,4401956936],
 [2674242048,3559924736,2774566984],
 [1583723008,3425707008,4821387400],
 [3408929792,4669478912,2673903688],
 [3408929792,4418734152,344801360],
 [2405806592,3559924736,4401956936],
 [3408929792,606117960,1196241488],
 [1415950848,238032384,2271250568],
 [1550168576,221255168,2271250568],
 [1449505280,221255168,2271250568]],
[[1548038656,3441959936,4821387400],
 [1413820928,237508096,4418734152],
 [1546134528,256185856,4401956936],
 [1413820928,220730880,2254473352],
 [2368356864,2317882880,2254473288],
 [1548038656,3475514368,4804610184],
 [1413820928,237508096,2237696072],
 [2353345024,505454664,1158415432],
 [2317882880,3612218880,2657126472],
 [2353345024,3576177664,4399872072],
 [1430667776,2317882880,2254473288],
 [1430667776,2317882880,4399872072],
 [2621780480,3609732096,2774566984],
 [2353345024,1445471232,2237696072],
 [3441959936,2218833992,2269451984],
 [2317882880,2657785344,2623572040],
 [1697129472,239408640,2218833992],
 [1428694016,239408640,2220918856],
 [1428694016,239408640,4418734288],
 [2317882880,4669478912,2623572040],
 [1445471232,222631424,2220918856],
 [2621780480,3441959936,4399872072],
 [1548038656,220730880,2254473352],
 [1682256384,237508096,2271250568],
 [1548038656,254285312,2254473352],
 [1682256384,237508096,4418734152],
 [2621780480,3475514368,4401956936],
 [2672112128,3559400448,2774566984],
 [1581593088,3425182720,4821387400],
 [2317882880,4669478912,2673903688],
 [1680352256,239408640,4418734152],
 [2403676672,3559400448,4401956936],
 [1411916800,239408640,4418734152],
 [1413820928,237508096,2271250568],
 [1548038656,220730880,2271250568],
 [1447375360,220730880,2271250568]],
[[1552491520,222565888,1180730440],
 [2385129984,1380193792,1197507656],
 [1552491520,256120320,1180730440],
 [2368356864,1380193792,1197507656],
 [2368356864,1380193792,1180730440],
 [1552491520,256120320,1163953224],
 [2385129984,1380193792,1163953224],
 [1447440896,1380193792,1163953224],
 [1380193792,3612218880,3848307784],
 [1430667776,1380193792,1180730440],
 [1430667776,1380193792,1180730440],
 [1430667776,1380193792,1180730440],
 [3616089088,2621707776,3848307784],
 [1447440896,1380193792,1163953224],
 [3448316928,4802754560,1147176008],
 [3582542848,2655262208,2623572040],
 [1703486464,239343104,1147176008],
 [1435051008,239343104,1147176008],
 [1435051008,239343104,1147176008],
 [3850978304,4668528640,2623572040],
 [1451828224,222565888,1147176008],
 [3448316928,2621716480,1180730440],
 [1552499712,222565888,1197507656],
 [1380193792,4535236608,1163953224],
 [1380193792,1163953224,256217112],
 [1686717440,239343104,1197507656],
 [3481871360,2621716480,1180730440],
 [3565757440,2672039424,3848307784],
 [3431539712,1163953224,373403728],
 [1380193792,4669478912,3831530568],
 [1686709248,239343104,1197507656],
 [3565757440,256120320,1180730440],
 [1418273792,239343104,1197507656],
 [1380193792,471900232,1164018256],
 [1380193792,1180730440,222662680],
 [1380193792,505454664,1147241040]],
[[3545248256,3442353152,4738555976],
 [3545248256,2385129984,4738555976],
 [3545248256,3475907584,4738555976],
 [3545248256,2368356864,4738555976],
 [3545248256,2368356864,4738555976],
 [3545248256,3475907584,4738555976],
 [3545248256,2385129984,4738555976],
 [3545248256,1447440896,4738555976],
 [3545248256,3612218880,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,3612218880,4738555976],
 [3545248256,1447440896,4738555976],
 [3545248256,1583784960,4738555976],
 [3545248256,2657785344,4738555976],
 [3545248256,4738555976,356664912],
 [3545248256,4738555976,356664912],
 [3545248256,4738555976,356664912],
 [3545248256,4669478912,4738555976],
 [3545248256,4738555976,4668405840],
 [3545248256,3442361344,4738555976],
 [3545248256,3442361344,4738555976],
 [3545248256,4535236608,4738555976],
 [3545248256,4738555976,3306047048],
 [3545248256,4535236608,4738555976],
 [3545248256,4738555976,4401018952],
 [3545248256,2674529792,4738555976],
 [3545248256,1583752192,4738555976],
 [3545248256,4669478912,4738555976],
 [3545248256,4738555976,1601340552],
 [3545248256,4738555976,526554760],
 [3545248256,4738555976,2234139344],
 [3545248256,4738555976,1414541824,1416212992],
 [3545248256,4738555976,1548759552,1550430720],
 [3545248256,4738555976,1448096256,1449767424]],
[[1550361600,222565888,2256619080],
 [2385129984,1363417088,3347129416],
 [1550361600,256120320,1584563336],
 [2368356864,1363417088,3347129416],
 [2368356864,1363417088,1180795472],
 [1550361600,256120320,3313583176],
 [2385129984,1363417088,3313583176],
 [1447440896,1363417088,3313574984],
 [2621707776,4683503616,1702962248],
 [1430667776,1363417088,3340834440],
 [1430667776,1363417088,1180795472],
 [1430667776,1363417088,1180795472],
 [3613959168,2621707776,1585521736],
 [1447440896,1363417088,1166099528],
 [3446187008,4802754560,1149322312],
 [3578009088,2653460480,1551975496],
 [1701356544,239343104,2223064648],
 [1432921088,239343104,2223064648],
 [1432921088,239343104,2223064648],
 [2772702720,4666726400,1551975496],
 [1449698304,222565888,1149322312],
 [3446187008,2621716480,1182868552],
 [3442361344,1363417088,1199645768],
 [239343104,2758326272,1166091336],
 [256120320,1158710344,478234184],
 [239343104,2758326272,1199645768],
 [3479741440,2621716480,1182868552],
 [3563627520,2672039424,1585521736],
 [3429409792,1585521736,3272344144],
 [2772702720,4666726400,1686185032],
 [1684579328,239343104,1601340552],
 [3563627520,256120320,3307280008],
 [1416143872,239343104,3844150920],
 [239343104,471933000,1158710344],
 [222565888,1175487560,2625717832],
 [222565888,505487432,1141933128]],
[[1547973120,3441992704,2256619080],
 [1413755392,4532508672,3307280008],
 [1546167296,4551088128,1584563336],
 [1413755392,1192264776,622923912],
 [2368356864,1363417088,1181319840],
 [1547973120,3475547136,2239841864],
 [1413755392,2385025024,2239841864],
 [2353279488,4670928896,3313583688],
 [3612218880,1363417088,3850454600],
 [2353279488,3576210432,3340834440],
 [1430667776,1363417088,3340834512],
 [1430667776,1363417088,3340834512],
 [2621714944,3609764864,3850454600],
 [2353279488,1445504000,3313583688],
 [3441992704,4802754560,2223064648],
 [2657785344,1363417088,2625717832],
 [1697162240,4534319104,2223064648],
 [1428726784,2386827264,2223064648],
 [1428726784,4534319104,2223064648],
 [1363417088,4669478912,4686219344],
 [1445504000,2370050048,1147765408],
 [2621714944,3441992704,2267092616],
 [1547973120,1192264776,2250315400],
 [1682190848,4536711168,3313583688],
 [1547973120,1158710344,2250315400],
 [1682190848,4532508672,2233538184],
 [2621714944,3475547136,2233538184],
 [2672046592,3559433216,2776712776],
 [1581527552,3425215488,2239841864],
 [1363417088,4669478912,2271838880],
 [1680385024,4534310912,1601340552],
 [2403611136,3559433216,3307280008],
 [1411949568,4534310912,3844150920],
 [1413755392,1158710344,639701128],
 [1547973120,1175487560,2267092616],
 [1447309824,1141933128,622923912]],
[[3545248256,3442353152,4738555976],
 [3545248256,2385129984,4738555976],
 [3545248256,3475907584,4738555976],
 [3545248256,2368356864,4738555976],
 [3545248256,2368356864,4738555976],
 [3545248256,3475907584,4738555976],
 [3545248256,2385129984,4738555976],
 [3545248256,1447440896,4738555976],
 [3545248256,3612218880,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,1430667776,4738555976],
 [3545248256,3612218880,4738555976],
 [3545248256,1447440896,4738555976],
 [3545248256,1583784960,4738555976],
 [3545248256,2657785344,4738555976],
 [3545248256,4738555976,356664912],
 [3545248256,4738555976,356664912],
 [3545248256,4738555976,356664912],
 [3545248256,4669478912,4738555976],
 [3545248256,4738555976,4668405840],
 [3545248256,3442361344,4738555976],
 [3545248256,3442361344,4738555976],
 [3545248256,4535236608,4738555976],
 [3545248256,4738555976,3306047048],
 [3545248256,4535236608,4738555976],
 [3545248256,4738555976,4401018952],
 [3545248256,2674529792,4738555976],
 [3545248256,1583752192,4738555976],
 [3545248256,4669478912,4738555976],
 [3545248256,4738555976,1601340552],
 [3545248256,4738555976,526554760],
 [3545248256,4738555976,2234139344],
 [3545248256,4738555976,1414541824,1416212992],
 [3545248256,4738555976,1548759552,1550430720],
 [3545248256,4738555976,1448096256,1449767424]],
[[1547973120,3442025472,4821387400],
 [1413755392,237573632,4418734152],
 [1546200064,256120320,4401956936],
 [1413755392,220796416,2254473352],
 [2368356864,1380193792,2254473288],
 [1547973120,3475579904,4804610184],
 [1413755392,237573632,2237696072],
 [2353279488,505454664,1158480968],
 [1380193792,3612218880,2657126472],
 [2353279488,3576243200,4401969224],
 [1430667776,1380193792,2254473288],
 [1430667776,1380193792,4401969224],
 [2621714944,3609797632,2774566984],
 [2353279488,1445536768,2237696072],
 [3442025472,2220931144,2269386448],
 [1380193792,2657785344,2623572040],
 [1697195008,239343104,2220931144],
 [1428759552,239343104,2220918856],
 [1428759552,239343104,4418734288],
 [1380193792,4669478912,2623572040],
 [1445536768,222565888,2220918856],
 [2621714944,3442025472,4401969224],
 [1547973120,220796416,2254473352],
 [1682190848,237573632,2271250568],
 [1547973120,254350848,2254473352],
 [1682190848,237573632,4418734152],
 [2621714944,3475579904,4401956936],
 [2672046592,3559465984,2774566984],
 [1581527552,3425248256,4821387400],
 [1380193792,4669478912,2673903688],
 [1680417792,239343104,4418734152],
 [2403611136,3559465984,4401956936],
 [1411982336,239343104,4418734152],
 [1413755392,237573632,2271250568],
 [1547973120,220796416,2271250568],
 [1447309824,220796416,2271250568]],
[[1550099456,2671777416,2794014344],
 [2385129984,3314107528,3408928976],
 [1550099456,2252355656,3850978440],
 [2368356864,4397734024,3850978440,471867464,2252452512],
 [2368356864,2252355656,3475580192],
 [1550099456,3850978440,2655000200],
 [2385129984,3314107528,3408928976],
 [1447440896,3342866056,1434829520],
 [3612218880,4802492488,1166394064],
 [1430667776,4399839304,2400223960],
 [1430667776,4399839304,3480257752],
 [1430667776,4399839304,3480257752],
 [3613697024,4803692616,2621445768],
 [1447440896,1166623880,3408928976],
 [3445924864,2218801224,509718816],
 [2657785344,1149846664,3408928976],
 [1701094400,2218801224,509718816],
 [1432658944,2223589000,3408928976],
 [1432658944,2760459912,3408928976],
 [4669478912,2621454408,1193878816],
 [1449436160,2218801224,629522640],
 [3445924864,2755672136,2402222880],
 [3442361344,2252347016,1686717576,627417296],
 [2758064128,2269124232,509714720],
 [3306047048,2252347016,258056408],
 [2758064128,3314107528,3408928976],
 [3479479296,2755672136,3314107528],
 [3563365376,4803692616,2671777416],
 [3429147648,1703494792,2671777416],
 [4669478912,2671786056,1149616848],
 [1684317184,2269132872,2777237128],
 [3563365376,522195080,2240366216],
 [1415881728,3846182536,241283360],
 [471867464,2794014344,2269229728],
 [2269124232,2760459912,224501976],
 [505421896,629753480,1149616848]],
[[4465927168,3442353152,2669680264],
 [2385129984,4465927168,3307214472],
 [4465927168,3475907584,2252355656],
 [2368356864,4465927168,4399831176],
 [2368356864,4465927168,2252355656],
 [4465927168,3475907584,2652903048],
 [2385129984,4465927168,3408928976],
 [1447440896,4465927168,3340768904],
 [4465927168,3612218880,4802492488],
 [1430667776,4465927168,4399839304],
 [1430667776,4465927168,4399839304],
 [1430667776,4465927168,4399839304],
 [4465927168,3612218880,4803692616],
 [1447440896,4465927168,3408928976],
 [4465927168,1583784960,2218801224],
 [4465927168,2657785344,4686219344],
 [4465927168,2218801224,361087184],
 [4465927168,355213392,241545240],
 [4465927168,355213392,241545240],
 [4465927168,4669478912,2621454408],
 [4465927168,2218801224,629522640],
 [4465927168,3442361344,4399839304],
 [4465927168,3442361344,2250249864],
 [4465927168,4535236608,2267027080],
 [4465927168,3306047048,2250249864],
 [4465927168,4535236608,2233472648],
 [4465927168,2755672136,392536272],
 [4465927168,2674529792,4803692616],
 [4465927168,1583752192,2669680264],
 [4465927168,4669478912,2671786056],
 [4465927168,2269132872,344309968],
 [4465927168,606085192,526554760],
 [4465927168,606085192,241545240],
 [4465927168,471867464,1164280528],
 [4465927168,2267027080,1181057744],
 [4465927168,505421896,1147503312]],
[[1548038656,3441992704,2669680264],
 [1413820928,2389227520,3307214472],
 [1546167296,2252355656,390239952],
 [1413820928,622858376,2248706184],
 [2368356864,2252355656,4482704408],
 [1548038656,3475547136,2652903048],
 [1413820928,2389227520,3609204432],
 [2353345024,4670928896,3340768904],
 [3612218880,4802492488,3313845968],
 [2353345024,3576210432,4399839304],
 [1430667776,4399839304,4482704408],
 [1430667776,4399839304,4482704408],
 [2621780480,3609764864,4803692616],
 [2353345024,1445504000,3609204432],
 [3441992704,2218801224,509718816],
 [2657785344,2215151752,3272409888],
 [1697162240,2218801224,241545240],
 [1428726784,3340768976,241545240],
 [1428726784,3340768976,241545240],
 [629491200,4670928896,2621454408],
 [1445504000,226838016,2218801224],
 [2621780480,3441992704,4399839304],
 [1548038656,2250249864,224763928],
 [1682256384,4536711168,2267027080],
 [1548038656,2250249864,258318360],
 [1682256384,4536711168,2233472648],
 [2621780480,3475547136,4399839304],
 [2672112128,3559433216,4803692616],
 [1581593088,3425215488,2669680264],
 [629491200,2671786056,4482704408],
 [1680385024,2269132872,2240104144],
 [2403676672,3559433216,3307214472],
 [1411949568,3844085384,241545240],
 [1413820928,639635592,2265483400],
 [1548038656,2267027080,224763928],
 [1447375360,622858376,2265483400]],
[[1548792320,1718191240,356520144],
 [1414574592,509777544,3271886112],
 [1552499200,3848897672,390074576],
 [1414574592,2374582784,474755144,1197769424],
 [1418281472,1181320328,624955600],
 [1548792320,1701414024,390074576],
 [1414574592,1164543112,3609204432],
 [2354098688,2402452184,509714720],
 [2626241024,258056408,3848373464,3612218880,5633113231798465248852214042,5633113231798465248852213986],
 [2354098688,1435058688,3345581192],
 [2357805568,1181320328,3340768976],
 [2357805568,3340768976,627155160],
 [2622534144,4803692616,3609204432],
 [2354098688,1164543112,3609204432],
 [1583784960,1550419080,2267027152],
 [2657785344,4686219344,3271886112],
 [629753344,4537235456,1550419080],
 [361317888,4537235456,1147765896],
 [361317888,4537235456,1684636808],
 [629753344,4671453184,4686219344],
 [227100160,4671453184,1147765896],
 [2622534144,3448325632,3345581192],
 [1548792320,3448325632,474755144,1197769424],
 [1683010048,241803288,2402452184],
 [1548792320,258580504,2626241024,1164214992],
 [1683010048,1465025232,241803288],
 [2622534144,3312026760,390074576],
 [2672865792,344540672,4803692616],
 [1582346752,210322944,1701414024],
 [2777235968,241279264,4669478912,629784712,3271886112,345,233],
 [1686716928,3848897672,1600750728,1601340552],
 [2404430336,1418281472,3312026760],
 [1418281472,3848897672,3307214544,241807384],
 [1414574592,2391360000,474755144,1164214992],
 [1548792320,225026072,2626241024,1180992208],
 [1448129024,2374582784,508309576,1147437776]],
[[1548005888,3442025472,2671777416],
 [1413788160,505417864,2240366216],
 [1546200064,1584563336,387977424],
 [1413788160,2374583808,4397734024],
 [2368356864,1174996104,4414511312],
 [1548005888,3475579904,2655000200],
 [1413788160,505417864,1158218888],
 [2353312256,505421896,2402452184],
 [3612218880,1703002840,478758400,258056408,5633113231797875169705918746,5633113231797875169705918690],
 [2353312256,3576243200,3342866056],
 [1430667776,1174996104,3342866128],
 [1430667776,3342866128,3272410400],
 [2621747712,3609797632,4803692616],
 [2353312256,1445536768,3611301584],
 [3442025472,4804884480,2269124304],
 [2657785344,2223589000,4412704976],
 [1697195008,4536449024,2269124304],
 [1428759552,4536449024,3342866128],
 [1428759552,4536449024,3342866128],
 [629753344,4670666752,4686219344],
 [1445536768,622858448,4412704976],
 [2621747712,3442025472,2269124232],
 [1548005888,3448325632,2252347016],
 [1682223616,2269124232,241803288],
 [1548005888,2252347016,258580504],
 [1682223616,2235569800,241803288],
 [2621747712,3475579904,2235569800],
 [2672079360,3559465984,4803692616],
 [1581560320,3425248256,2671777416],
 [629753344,241279264,2772440712,3272410400,1398729032006368144422142298,1398729032006368144422142186],
 [1680417792,1601340552,241807384],
 [2403643904,3559465984,3309311624],
 [1411982336,3846182536,241807384],
 [1413788160,2391361024,4414511240],
 [1548005888,2269124232,225026072],
 [1447342592,227100160,4414511240]],
[[1550099456,2256619080,356618448],
 [2385129984,3340837960,2776744656],
 [1550099456,2253404232,3850454152],
 [2368356864,3340837960,2386932512],
 [2368356864,2253404232,2334724384],
 [1550099456,3313583176,390172880],
 [2385129984,3313583176,3612350160],
 [1447440896,3307283528,2400223960],
 [3612218880,1696670792,4803541064],
 [1430667776,4400887880,2400223960],
 [1430667776,4400887880,3473966296],
 [1430667776,4400887880,3473966296],
 [3613697024,1579230280,3306047112],
 [1447440896,1166099528,3612350160],
 [3445924864,1149322312,373403728],
 [2657785344,1551975496,4804884480,627155152],
 [1701094400,2223064648,2270172880],
 [1432658944,2223064648,3343914704],
 [1432658944,2223064648,3343914704],
 [4669478912,1551975496,4670666752,2773489360],
 [1449436160,1149322312,625053904],
 [3445924864,1176577096,2756720712],
 [3442361344,1193354312,2382922392],
 [2758064128,1159799880,507875616],
 [1159799880,608284824,2382922392],
 [2758064128,1193354312,2773489360],
 [3479479296,1176577096,2756720712],
 [3563365376,1579230280,1703002704],
 [3429147648,1579230280,1166131792],
 [4669478912,1679893576,2672834632],
 [1684317184,2270181448,2776712840],
 [3563365376,522260616,1178710608],
 [1415881728,2776712840,1195487824],
 [471933000,641831064,3307283528,2269492000,1432704686751926845367419090,1432704686751926845367419034],
 [1176577096,608284824,2399699608],
 [505487432,1149354576,622923912,625053848,1433309149661734297393725650,1433309149661734297393725594]],
[[1550103040,2256618064,355473104],
 [1415885312,3340870728,509777544],
 [3475907584,2253142088,3850486920],
 [1415885312,3340870728,625021136],
 [2368356864,2253142088,1397035296],
 [1550103040,3313615944,390140112],
 [1415885312,3313615944,3610253008],
 [2355409408,505520200,1166099024],
 [3612218880,1696703560,4803278920],
 [2355409408,622960712,4400625736],
 [1430667776,4400625736,3473179864],
 [1430667776,4400625736,3473179864],
 [2623844864,1579263048,1702969936],
 [2355409408,505520200,1166099024],
 [1583784960,1149355080,2268075728],
 [2657785344,1552008264,4804884480,3845134032],
 [4536449024,2219587656,360793680],
 [4536449024,1145123408,3341817552],
 [4536449024,1145123408,3341817552],
 [4669478912,1552008264,4670666752,2771392208],
 [4670666752,1149355080,625021136],
 [2623844864,1176609864,356585680],
 [1550103040,1193387080,625021136],
 [1684320768,1159832648,507842848],
 [1550103040,1159832648,3313583696,253858008],
 [1684320768,1193387080,2771392208],
 [2623844864,1176609864,390140112],
 [2674176512,1579263048,1702969936],
 [1583657472,1166132296,339808464],
 [4669478912,1679926344,2672572488],
 [1679926344,2269919304,2239840976],
 [2405741056,606183496,1178677840],
 [606183496,1195455056,3308263120],
 [1415885312,3307316296,2269459232],
 [1550103040,1176609864,220303576,281,225,485124283151998335836324042,485124283151998335836323930],
 [1449439744,3290539080,2269459232]],
[[1552229376,221255168,1180730440],
 [2385129984,1197507656,2774631120],
 [1552229376,254809600,1180730440],
 [2368356864,1197507656,3272147616],
 [2368356864,1180730440,4417657040],
 [1552229376,254809600,1163953224],
 [2385129984,1163953224,3610253008],
 [1447440896,1163953224,2405794520],
 [2620397056,3848307784,260415704],
 [1430667776,1180730440,2271314640],
 [1430667776,1180730440,3341817552],
 [1430667776,1180730440,3341817552],
 [3615826944,2620397056,3848307784],
 [1447440896,1163953224,3610253008],
 [3448054784,4803540992,1147176008],
 [3582280704,2653951488,2623572040],
 [1703224320,238032384,1147176008],
 [1434788864,238032384,1147176008],
 [1434788864,238032384,1147176008],
 [3850716160,4669315072,2623572040],
 [1451566080,221255168,1147176008],
 [3448054784,2622502912,1180730440],
 [1552237568,221255168,1197507656],
 [238032384,612713984,1163953224],
 [254809600,478496256,1163953224],
 [1686455296,238032384,1197507656],
 [3481609216,2622502912,1180730440],
 [3565495296,2670728704,3848307784],
 [3431277568,1163953224,373403728],
 [2771392000,3831530568,3272147616],
 [1686447104,238032384,1197507656],
 [3565495296,254809600,1180730440],
 [1418011648,238032384,1197507656],
 [238032384,471900232,1164018256],
 [221255168,2625979904,1180730440],
 [221255168,505454664,1147241040]],
[[1550168576,221255168,4821387400],
 [1415950848,238032384,3340805192],
 [1552262144,254809600,4401956936],
 [1415950848,221255168,3340805192],
 [2368356864,3238791240,2252419664],
 [1550168576,254809600,4804610184],
 [1415950848,238032384,2237696072],
 [2355474944,4669323264,3307250760],
 [2620397056,1696638024,2248770208],
 [2355474944,622895176,4400625736],
 [1430667776,3238791240,1178677840],
 [1430667776,3238791240,1178677840],
 [2623910400,3610252800,1579197512],
 [2355474944,4669323264,2237696072],
 [3448087552,4803540992,2220931144],
 [3582313472,2653951488,2623572040],
 [1703257088,238032384,2220931144],
 [1434821632,238032384,2220918856],
 [1434821632,238032384,1145123408],
 [3850748928,4669315072,2623572040],
 [1451598848,221255168,2220918856],
 [2623910400,221255168,1176544328],
 [1550168576,221255168,1193321544],
 [1684386304,238032384,1159767112],
 [1550168576,254809600,1159767112],
 [1684386304,238032384,1193321544],
 [2623910400,254809600,1176544328],
 [2674242048,3559921152,1579197512],
 [1583723008,204477952,4821387400],
 [2771392000,1679860808,2265547424],
 [1686479872,238032384,4418734152],
 [2405806592,606117960,4396419144],
 [1418044416,238032384,4418734152],
 [1415950848,238032384,3307250760],
 [1550168576,221255168,1176544328],
 [1449505280,221255168,3290473544]],
[[3442353152,1180795976,3238791248],
 [2385129984,1197573192,3238791248],
 [1552237056,254809600,1180795976],
 [1418019328,221255168,1197573192],
 [1418019328,221255168,1180795976],
 [3475907584,1164018760,3238791248],
 [2385129984,1164018760,3238791248],
 [1447440896,1164018760,3238791248],
 [2625978880,3610252800,3848373320],
 [2357543424,622960712,1180729936],
 [2357543424,622960712,2248935496],
 [2357543424,622960712,1180729936],
 [2620397056,3848373320,1447080528],
 [1447440896,1164018760,3238791248],
 [1583784960,1147241544,3238791248],
 [3576698368,2757788240,3271886112],
 [238032384,629491200,1147241544],
 [238032384,361055744,1147241544],
 [238032384,361055744,1147241544],
 [2771392000,2757788240,237084960],
 [221255168,1147241544,373338192],
 [1552237056,221255168,1180795976],
 [1552237056,221255168,1197573192],
 [2760196608,238032384,1164018760],
 [2625978880,254809600,1164018760],
 [1686454784,238032384,1197573192],
 [1552237056,254809600,1180795976],
 [3559921152,3848373320,1447080528],
 [1583752192,1164018760,3238791248],
 [2776973824,4667217920,3831596104],
 [1686454784,238032384,1197573192],
 [1418019328,254809600,1180795976],
 [1418019328,238032384,1197573192],
 [2391097856,471965768,1163952720],
 [2625978880,221255168,1180795976],
 [2374320640,505520200,1147175504]],
[[1550164992,223352320,2256619080],
 [2385129984,3340837960,3238791248],
 [1552269824,256906752,1584563336],
 [1418052096,223352320,3340837960],
 [1418052096,223352320,2252386896],
 [1550164992,256906752,2239841864],
 [2385129984,2239841864,3238791248],
 [1447440896,3307283528,3238791248],
 [2626011648,3612349952,1696670792],
 [2357576192,622927944,1178645072],
 [2357576192,622927944,2249197640],
 [2357576192,622927944,1178645072],
 [3613762560,2622494208,1579230280],
 [1447440896,3313583688,3238791248],
 [3445990400,2223064648,373338192],
 [3578795520,2625717832,4687169616],
 [1701159936,240129536,2223064648],
 [1432724480,240129536,2223064648],
 [1432724480,240129536,2223064648],
 [2773489152,1681961552,237052192],
 [1449501696,223352320,2218832464],
 [1552269824,223352320,1176577096],
 [1552269824,223352320,1193354312],
 [2760229376,240129536,1159799880],
 [2626011648,256906752,1159799880],
 [1686487552,240129536,1193354312],
 [1552269824,256906752,1176577096],
 [3563430912,2672825856,1579230280],
 [3429213184,1579230280,3238791248],
 [2777006592,4667217920,1679893576],
 [1686487552,240129536,1601340552],
 [1418052096,256906752,2239841928],
 [1418052096,240129536,2776712840],
 [2391130624,471933000,3238791248],
 [2626011648,223352320,1176577096],
 [2374353408,505487432,3238791248]],
[[1550070272,2670270088,2257437264],
 [1415852544,3341624392,509777544],
 [1550066688,2253437000,3850978440],
 [1415852544,3341624392,2777006800],
 [2368356864,2253437000,3475580192],
 [1550070272,3314369608,390436560],
 [1415852544,3314369608,3611662032],
 [2355376640,510697544,3308069960],
 [3612218880,1697457224,4803573832],
 [2355376640,628138056,3341358728],
 [1430667776,4400920648,3343226576],
 [1430667776,4400920648,3343226576],
 [2623812096,1580016712,1703789136],
 [2355376640,510697544,1166885960],
 [3445892096,1150108744,376483920],
 [2657785344,1552761928,1682813520,1193878816],
 [1701061632,2219882568,2269484752],
 [1432626176,1145942608,241217688],
 [1432626176,1145942608,506009376],
 [4669478912,1552761928,2622535752,1193878816],
 [1449403392,1150108744,625317584],
 [2623812096,1177363528,359702736],
 [1550070272,1194140744,628138192],
 [1684288000,1160586312,2401278104],
 [1550070272,1160586312,2384500888],
 [1684288000,1194140744,2772801232],
 [2623812096,1177363528,393257168],
 [2674143744,1580016712,1703789136],
 [1583624704,1166885960,340104912],
 [4669478912,1680680008,2672867400],
 [1684284416,2270214216,2770933384],
 [2405708288,611360840,3307804296],
 [1415848960,3844675208,1196274256],
 [1415852544,3308069960,2269492000],
 [1550070272,1177363528,2401278104],
 [1449406976,3291292744,2269492000]],
[[1550332416,4738555976,2257437264],
 [1416114688,4738555976,509777544],
 [1550328832,4738555976,1584563336],
 [1416114688,4738555976,2777006800],
 [2368356864,4738555976,2253238864],
 [1550332416,4738555976,2240660048],
 [1416114688,4738555976,2240660048],
 [2355638784,4738555976,1166918224],
 [3612218880,4738555976,1435353680],
 [2355638784,4738555976,1179497040],
 [1430667776,4738555976,1179497040],
 [1430667776,4738555976,1179497040],
 [2624074240,4738555976,4803692616],
 [2355638784,4738555976,1447932496],
 [3446154240,4738555976,2219684432],
 [2657785344,4738555976,1682813520],
 [1701323776,4738555976,1145942608],
 [1432888320,4738555976,1145942608],
 [1432888320,4738555976,1145942608],
 [4669478912,4738555976,1682813520],
 [1449665536,4738555976,2219684432],
 [2624074240,4738555976,356882128],
 [1550332416,4738555976,625317584],
 [1684550144,4738555976,2402452184],
 [1550332416,4738555976,2252707616],
 [1684550144,4738555976,1465025232],
 [2624074240,4738555976,2235930320],
 [2674405888,4738555976,4803692616],
 [1583886848,4738555976,1166918224],
 [4669478912,4738555976,1418576464],
 [1684546560,4738555976,1601340552],
 [2405970432,4738555976,1179497040],
 [1416111104,4738555976,1196274256],
 [1416114688,4738555976,2269492000],
 [1550332416,4738555976,2269484832],
 [1449669120,4738555976,1150141008]],
[[1550070272,2670270088,4751138896],
 [1415852544,3341624392,505450632],
 [1550066688,2252388424,3850978440],
 [1415852544,3341624392,622891144],
 [2368356864,2252388424,2200508064],
 [1550070272,3314369608,2652936328],
 [1415852544,3314369608,505450632],
 [2355376640,505454664,3308069960],
 [3612218880,1697457224,4802525256],
 [2355376640,622895176,3341358728],
 [1430667776,4399872072,3343226576],
 [1430667776,4399872072,3343226576],
 [2623812096,1580016712,4751138896],
 [2355376640,505454664,1166885960],
 [3445892096,1150108744,4751138896],
 [2657785344,1552761928,4751138896],
 [1701061632,2218833992,2269484752],
 [1432626176,4751138896,237573792],
 [1432626176,4751138896,506009376],
 [4669478912,1552761928,4751138896],
 [1449403392,1150108744,4751138896],
 [2623812096,1177363528,2267060360],
 [1550070272,1194140744,2250283144],
 [1684288000,1160586312,2267060360],
 [1550070272,1160586312,2250283144],
 [1684288000,1194140744,2233505928],
 [2623812096,1177363528,2233505928],
 [2674143744,1580016712,4751138896],
 [1583624704,1166885960,2669713544],
 [4669478912,1680680008,2671818824],
 [1684284416,2269165640,2770933384],
 [2405708288,606117960,3307804296],
 [1415848960,3844675208,4751138896],
 [1415852544,3308069960,639668360],
 [1550070272,1177363528,2267060360],
 [1449406976,3291292744,622891144]],
[[1548792320,3448316928,4755300424],
 [1414574592,4755300424,509777544],
 [1552499200,4551907328,4755300424],
 [1414574592,2374582784,4755300424],
 [1418281472,2370869248,4755300424],
 [1548792320,3481871360,4755300424],
 [1414574592,4755300424,4686252240],
 [2354098688,4755300424,2402452184],
 [2626241024,4686125056,4755300424],
 [2354098688,1435058688,4755300424],
 [2357805568,4755300424,1181778512],
 [2357805568,4755300424,1181778512],
 [2622534144,3616089088,4755300424],
 [2354098688,1451828224,4755300424],
 [3448316928,4803573760,4755300424],
 [3582542848,2656081920,4755300424],
 [1703486464,4535138304,4755300424],
 [1435051008,2387646464,4755300424],
 [1435051008,4535138304,4755300424],
 [3850978304,4669347840,4755300424],
 [1451828224,2370869248,4755300424],
 [2622534144,3448316928,4755300424],
 [1548792320,3448325120,4755300424],
 [1683010048,4755300424,2402452184],
 [1548792320,4755300424,2626241024,1165001296],
 [1683010048,4755300424,1465025232],
 [2622534144,3481871360,4755300424],
 [2672865792,3565757440,4755300424],
 [1582346752,3431539712,4755300424],
 [2777235968,4669347840,4755300424],
 [1686716928,4535130112,4755300424],
 [2404430336,1418281472,4755300424],
 [1418281472,4535130112,4755300424],
 [1414574592,2391360000,4755300424],
 [1548792320,4755300424,2626241024,1181778512],
 [1448129024,2374582784,4755300424]],
[[1550103040,3448316928,1180697672],
 [1415885312,237573632,1197474888],
 [1552491520,4551120896,1180697672],
 [1415885312,3448325120,1197474888],
 [2368356864,442500168,1175487056],
 [1550103040,3481871360,1163920456],
 [1415885312,237573632,1163920456],
 [2355409408,505421896,1158480968],
 [2619938304,4685338624,3848275016],
 [2355409408,3582534656,1180697672],
 [1430667776,442500168,1175487056],
 [1430667776,442500168,1175487056],
 [2623844864,3616089088,3848275016],
 [2355409408,1451828224,1163920456],
 [3448316928,4802787328,1147143240],
 [3582542848,2655295488,1686225488],
 [1703486464,4534351872,1147143240],
 [1435051008,2386860032,1147143240],
 [1435051008,4534351872,1147143240],
 [3850978304,4668561408,1686225488],
 [1451828224,2370082816,1147143240],
 [2623844864,3448316928,1180697672],
 [1550103040,3448325120,1197474888],
 [1684320768,237573632,1163920456],
 [1550103040,254350848,1163920456],
 [1684320768,237573632,1197474888],
 [2623844864,3481871360,1180697672],
 [2674176512,3565757440,3848275016],
 [1583657472,3431539712,1163920456],
 [2770933248,4668561408,3831497800],
 [1686709248,4534343680,1197474888],
 [2405741056,3565757440,1180697672],
 [1418273792,4534343680,1197474888],
 [1415885312,237573632,1163920456],
 [1550103040,220796416,1180697672],
 [1449439744,220796416,1147143240]],
[[1548792320,3448349696,4738523208],
 [1414574592,4738523208,509777544],
 [1552531968,4551907328,4738523208],
 [1414574592,2374615552,4738523208],
 [1418314240,2370869248,4738523208],
 [1548792320,3481904128,4738523208],
 [1414574592,4738523208,4686252240],
 [2354098688,4738523208,2402452184],
 [2626273792,4686125056,4738523208],
 [2354098688,1435091456,4738523208],
 [2357838336,4738523208,1179693648],
 [2357838336,4738523208,1179693648],
 [2622534144,3616121856,4738523208],
 [2354098688,1451860992,4738523208],
 [3448349696,4803573760,4738523208],
 [3582575616,2656081920,4738523208],
 [1703519232,4535138304,4738523208],
 [1435083776,2387646464,4738523208],
 [1435083776,4535138304,4738523208],
 [3851011072,4669347840,4738523208],
 [1451860992,2370869248,4738523208],
 [2622534144,3448349696,4738523208],
 [1548792320,3448357888,4738523208],
 [1683010048,4738523208,2402452184],
 [1548792320,4738523208,2626273792,1160782920,3314370120],
 [1683010048,4738523208,1465025232],
 [2622534144,3481904128,4738523208],
 [2672865792,3565790208,4738523208],
 [1582346752,3431572480,4738523208],
 [2777268736,4669347840,4738523208],
 [1686749696,4535130112,4738523208],
 [2404430336,1418314240,4738523208],
 [1418314240,4535130112,4738523208],
 [1414574592,2391392768,4738523208],
 [1548792320,4738523208,2626273792,1177560136,2267092640],
 [1448129024,2374615552,4738523208]],
[[4465894400,3442353152,2669778568],
 [2385129984,4465894400,3307312776],
 [1552237056,3476038656,1584563336],
 [1418019328,1198523464,622956680],
 [1418019328,2368739328,1534107728],
 [4465894400,3475907584,2653001352],
 [2385129984,4465894400,1534107728],
 [1447440896,4465894400,3340867208],
 [2625978880,4683995136,1534107728],
 [2357543424,3576701952,3340867208],
 [2357543424,1429218304,1534107728],
 [2357543424,1429218304,1534107728],
 [4465894400,3612218880,4803692616],
 [1447440896,4465894400,1534107728],
 [4465894400,1583784960,1534107728],
 [4465894400,2657785344,1534107728],
 [4465894400,1534107728,356664912],
 [4465894400,1534107728,356664912],
 [4465894400,1534107728,356664912],
 [4465894400,4669478912,1534107728],
 [4465894400,1534107728,4668405840],
 [1552237056,3442484224,2267125384],
 [1552237056,1198523464,2250348168],
 [2760196608,1164969032,2267125384],
 [2625978880,1164969032,2250348168],
 [1686454784,4533000192,2233570952],
 [1552237056,3476038656,2233570952],
 [4465894400,2674529792,4803692616],
 [4465894400,1583752192,2669778568],
 [2776973824,4667217920,1534107728],
 [1686454784,4533000192,1601340552],
 [1418019328,4549777408,3307312776],
 [1418019328,4533000192,3844183688],
 [2391097856,471965768,1164969032],
 [2625978880,1181746248,2267125384],
 [2374320640,505520200,1148191816]],
[[1550328832,222664192,2669745800],
 [2385129984,1192232008,3313583240],
 [1552269824,3479708672,1584563336],
 [1418052096,1192232008,622923912],
 [1418052096,2368215040,1180729936],
 [1550328832,256218624,3313583176],
 [2385129984,1158677576,459309648],
 [1447440896,1158677576,3340834440],
 [2626011648,4683470848,1702962248],
 [2357576192,3580371968,3340834440],
 [2357576192,1432888320,1180729936],
 [2357576192,1432888320,1180729936],
 [3613926400,2621806080,1585521736],
 [1447440896,1158677576,459309648],
 [3446154240,1149322312,373338192],
 [3578107392,2653427712,1551975496],
 [1701323776,239441408,1147175504],
 [1432888320,239441408,1147175504],
 [1432888320,239441408,1147175504],
 [2772801024,4666693632,1551975496],
 [1449665536,222664192,1149322312],
 [1552269824,3446154240,1182868552],
 [1552269824,1192232008,2250315400],
 [2760229376,1158677576,2267092616],
 [2626011648,1158677576,2250315400],
 [1686487552,4532475904,1199645768],
 [1552269824,3479708672,1182868552],
 [3563594752,2672137728,1585521736],
 [3429377024,1585521736,459309648],
 [2777006592,4666693632,1686185032],
 [1686487552,4532475904,1601340552],
 [1418052096,4549253120,3307280008],
 [1418052096,4532475904,3844150920],
 [2391130624,471933000,1158677576],
 [2626011648,1175454792,2267092616],
 [2374353408,505487432,1141900360]],
[[4482671616,3442353152,2256619080],
 [2385129984,4482671616,3307280008],
 [1552269824,3476038656,1584563336],
 [1418052096,3341821000,622923912],
 [1418052096,2368739328,1517330512],
 [4482671616,3475907584,2239841864],
 [2385129984,4482671616,2239841864],
 [1447440896,4482671616,3313583688],
 [2626011648,4683995136,3850454600],
 [2357576192,3576701952,3340834440],
 [2357576192,1429218304,1517330512],
 [2357576192,1429218304,1517330512],
 [4482671616,3612218880,3850454600],
 [1447440896,4482671616,3313583688],
 [4482671616,1583784960,2223064648],
 [4482671616,2657785344,2625717832],
 [4482671616,2223064648,2269419728],
 [4482671616,2223064648,359702608],
 [4482671616,2223064648,359702608],
 [4482671616,4669478912,1517330512],
 [4482671616,1517330512,4668405840],
 [1552269824,3442484224,2267092616],
 [1552269824,1194337352,2250315400],
 [2760229376,1160782920,2267092616],
 [2626011648,1160782920,2250315400],
 [1686487552,4533000192,2233538184],
 [1552269824,3476038656,2233538184],
 [4482671616,2674529792,2776712776],
 [4482671616,1583752192,2239841864],
 [2777006592,4667217920,1517330512],
 [1686487552,4533000192,1601340552],
 [1418052096,4549777408,3307280008],
 [1418052096,4533000192,3844150920],
 [2391130624,471933000,3308266568],
 [2626011648,1177560136,2267092616],
 [2374353408,505487432,3291489352]],
[[1548005888,3441959936,2256619080],
 [1413788160,4532475904,3307280008],
 [1546134528,4551120896,1584563336],
 [1413788160,1192232008,622923912],
 [2368356864,2301106176,3408732448],
 [1548005888,3475514368,2239841864],
 [1413788160,2384992256,2239841864],
 [2353312256,505487432,1158677576],
 [3612218880,2301106176,3850454600],
 [2353312256,3576177664,3340834440],
 [1430667776,2301106176,3340834512],
 [1430667776,2301106176,3340834512],
 [2621747712,3609732096,3850454600],
 [2353312256,1445471232,3313583688],
 [3441959936,4802787328,2223064648],
 [2657785344,2301106176,2625717832],
 [1697129472,4534351872,2223064648],
 [1428694016,2386860032,2223064648],
 [1428694016,4534351872,2223064648],
 [2301106176,4669478912,4686219344],
 [1445471232,2370082816,1149878944],
 [2621747712,3441959936,2267092616],
 [1548005888,1192232008,2250315400],
 [1682223616,1158677576,2267092616],
 [1548005888,1158677576,2250315400],
 [1682223616,4532475904,2233538184],
 [2621747712,3475514368,2233538184],
 [2672079360,3559400448,2776712776],
 [1581560320,3425182720,2239841864],
 [2301106176,4669478912,3408732448],
 [1680352256,4534343680,1601340552],
 [2403643904,3559400448,3307280008],
 [1411916800,4534343680,3844150920],
 [1413788160,1158677576,639701128],
 [1548005888,1175454792,2267092616],
 [1447342592,1141900360,622923912]],
[[1550099456,2794014344,357570256],
 [2385129984,3314107528,2388965376,1465025232,3341362464],
 [1550099456,2253404232,3850978440],
 [2368356864,2386932512,3850978440,345,233,1587447192959671248194961834,1587447192959671248194961778],
 [2368356864,2253404232,3475580192],
 [1550099456,3850978440,391124688],
 [2385129984,3314107528,3612350160],
 [1447440896,1434829520,2400223960],
 [3612218880,4803541064,1166394064],
 [1430667776,4400887880,2400223960],
 [1430667776,4400887880,3473966296],
 [1430667776,4400887880,3473966296],
 [3613697024,4803692616,478758536],
 [1447440896,1166623880,3612350160],
 [3445924864,2219849800,509980960],
 [2657785344,1149846664,4804884480,627417296],
 [1701094400,2219849800,509980960],
 [1432658944,2223589000,3343914704],
 [1432658944,2760459912,3343914704],
 [4669478912,2622502984,1193878816],
 [1449436160,2219849800,4417820880],
 [3445924864,2756720712,2402222880],
 [3442361344,2382922392,1686717576,627417296],
 [2758064128,2402452184,509976864],
 [3306047048,2382922392,258056408],
 [2758064128,3314107528,241541408],
 [3479479296,2756720712,3314107528],
 [3563365376,4803692616,258060440],
 [3429147648,1703494792,2403447448],
 [4669478912,2672834632,1149616848],
 [1684317184,2270181448,2777237128],
 [3563365376,526554760,1178972960],
 [1415881728,2777237128,241545504],
 [2794014344,2269492000,2793521816,409,241,4181978528135050143783293938,4181978528135050143783293882,1432704686751926845367419090,1432704686751926845367419034],
 [2760459912,2399699608,224501976],
 [629753480,1149616848,2269492000,345,233,1433309149661734297393725650,1433309149661734297393725594]],
[[1550103040,2256880336,355473104],
 [1415885312,3314140296,2386899744],
 [3475907584,2253142088,3851011208],
 [1415885312,3851011208,2386899744],
 [2368356864,2253142088,3475612960],
 [1550103040,3851011208,389027536],
 [1415885312,3314140296,3610253008],
 [2355409408,4803278920,1434796752],
 [3612218880,4803278920,1166361296],
 [2355409408,4400625736,1434796752],
 [1430667776,4400625736,3473179864],
 [1430667776,4400625736,3473179864],
 [2623844864,4803692616,3610253008],
 [2355409408,4803278920,1166656648],
 [1583784960,2219587656,4804884480,2265618128],
 [2657785344,1149879432,4804884480,3845134032],
 [4536449024,2219587656,361055952],
 [4536449024,356664912,3341817552],
 [4536449024,356664912,3341817552],
 [4669478912,2622240840,1193911584],
 [4670666752,2219587656,629491408],
 [2623844864,4400625736,2265618128],
 [1550103040,623908560,610906248,3850716880,1552041340202741444299523938,1552041340202741444299523882],
 [1684320768,3582281424,510239008],
 [1550103040,3313845968,258056408],
 [1684320768,3314140296,4536449024,4535236608],
 [2623844864,4400625736,3314140296],
 [2674176512,4803692616,3559921360],
 [1583657472,1703527560,338695888],
 [4669478912,2672572488,1149584080],
 [2269919304,1418019536,3439625432],
 [2405741056,1418019536,3308263120],
 [1418019536,3308263120,241807648],
 [1415885312,2269459232,81645290893804705109353442,81645290893804705109353274,4027236020774384227758707658,4027236020774384227758707322,61778813464684700925432458,61778813464684700925432402,81773858504294478186390290,81773858504294478186390178],
 [1550103040,224501976,610906248,281,225,61778592680216568664036042,61778592680216568664035930,4182359969908658176612960098,4182359969908658176612960042],
 [1449439744,1149584080,2269459232,62383276374492152951739018,62383276374492152951738962,2670214989685007830634996626,2670214989685007830634996402]],
[[1550365184,356520144,2256880336],
 [1416147456,3314140296,2386899744],
 [3475907584,2253142088,3851011208],
 [1416147456,3851011208,2386899744],
 [2368356864,2253142088,3475088672],
 [1550365184,3851011208,390074576],
 [1416147456,3314140296,3609204432],
 [2355671552,4803278920,1434796752],
 [3612218880,4803278920,1166361296],
 [2355671552,4400625736,1434796752],
 [1430667776,4400625736,3473179864],
 [1430667776,4400625736,3473179864],
 [2624107008,4803692616,3609204432],
 [2355671552,4803278920,1166656648],
 [1583784960,2219587656,4805146624,2265618128],
 [2657785344,1149879432,4805146624,3844085456],
 [4536711168,2219587656,361055952],
 [4536711168,356664912,3340768976],
 [4536711168,356664912,3340768976],
 [4669478912,2622240840,1193387296],
 [4670928896,2219587656,629491408],
 [2624107008,4400625736,2265618128],
 [1550365184,624955600,610906248,3850716880,4261209319181777857879507298,4261209319181777857879507242],
 [1684582912,3582281424,509714720],
 [1550365184,3313845968,258056408],
 [1684582912,3314140296,4536711168,4535236608],
 [2624107008,4400625736,3314140296],
 [2674438656,4803692616,3558872784],
 [1583919616,1703527560,339742928],
 [4669478912,2672572488,1149584080],
 [2269919304,1418019536,3439625432],
 [2406003200,1418019536,3307214544],
 [1418019536,3307214544,241283360],
 [1416147456,2269459232,474755144,5576520094432584656740426722,5576520094432584656740426554,5575280307641230915066143506,5575280307641230915066143394],
 [1550365184,224501976,474755144,281,225,4182359969908413469794533730,4182359969908413469794533674],
 [1449701888,629784712,1149584080]]]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c0 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 rows) (List.take 12 k2grid) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c1 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.take 12 (List.drop 12 rows)) (List.take 12 (List.drop 12 k2grid)) = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 120000 in
theorem k2OK_c2 : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) (List.drop 12 (List.drop 12 rows)) (List.drop 12 (List.drop 12 k2grid)) = true := by
  decide +kernel

theorem k2OK : zipOK (fun r g => zipOK (fun c e => k2fam r c e) cols g) rows k2grid = true :=
  shd_zip_chunks 12 _ _ k2OK_c0 (shd_zip_chunks 12 _ _ k2OK_c1 (k2OK_c2))

theorem shd_two (s : Tr) (h : (leaves s).length = 2) :
    ∃ op a b, s = Tr.node op (Tr.leaf a) (Tr.leaf b) := by
  cases s with
  | leaf a => simp [leaves] at h
  | node op s1 s2 =>
    change (leaves s1 ++ leaves s2).length = 2 at h
    rw [List.length_append] at h
    have h1 := shd_leaves_pos s1
    have h2 := shd_leaves_pos s2
    cases s1 with
    | node _ x y =>
      have := shd_leaves_pos x
      have := shd_leaves_pos y
      change (leaves x ++ leaves y).length + _ = 2 at h
      rw [List.length_append] at h
      omega
    | leaf a =>
      cases s2 with
      | node _ x y =>
        have := shd_leaves_pos x
        have := shd_leaves_pos y
        change _ + (leaves x ++ leaves y).length = 2 at h
        rw [List.length_append] at h
        omega
      | leaf b => exact ⟨op, a, b, rfl⟩

theorem shd_mem_tagL {r c : List M} {e : Bool × M} (h : e ∈ tagL r c) :
    (e.1 = false ∧ e.2 ∈ r) ∨ (e.1 = true ∧ e.2 ∈ c) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, hm⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, hm⟩

theorem shd_fam_inj {r c : List M} (hr : ∀ m ∈ r, 0 < m.val ∧ m.val < 31) {e e' : Bool × M}
    (he : e ∈ tagL r c) (he' : e' ∈ tagL r c) (h : den e.1 e.2 = den e'.1 e'.2) : e = e' := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨e1', e2'⟩ := e'
  rcases shd_mem_tagL he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases shd_mem_tagL he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
    simp only at h1 h2 h1' h2' h <;> subst h1 h1'
  · rw [den_eq_row h]
  · exact (shd_rc e2 e2' (hr e2 h2).1 (hr e2 h2).2 h).elim
  · exact (shd_rc e2' e2 (hr e2' h2').1 (hr e2' h2').2 h.symm).elim
  · rw [den_eq_col h]

theorem shd_tagL_nodup {r c : List M} (hr : r.Nodup) (hc : c.Nodup) : (tagL r c).Nodup := by
  refine List.nodup_append'.mpr ⟨hr.map (by intro a b h; simpa using h),
    hc.map (by intro a b h; simpa using h), ?_⟩
  intro e h1 h2
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨m', _, e'⟩ := List.mem_map.mp h2
  simp at e'

theorem shd_getF_mem {r c : List M} (hl : (tagL r c).length = 8) {i : Nat} (hi : i < 8) :
    getF r c i ∈ tagL r c := by
  simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tagL r c).length by omega),
    Option.getD_some]
  exact List.getElem_mem _

theorem shd_idx {r c : List M} (hl : (tagL r c).length = 8) {e : Bool × M} (he : e ∈ tagL r c) :
    ∃ i < 8, getF r c i = e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨i, by omega, by simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]⟩

theorem shd_getF_inj {r c : List M} (hl : (tagL r c).length = 8) (nd : (tagL r c).Nodup) {i j : Nat}
    (hi : i < 8) (hj : j < 8) (h : getF r c i = getF r c j) : i = j := by
  simp only [getF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (tagL r c).length by omega),
    List.getElem?_eq_getElem (show j < (tagL r c).length by omega), Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff nd).mp h

theorem shd_zforced {r c : List M} {z : Tr} {P : Finset Tab} (vz : tv z = {p | table 21407937 p = true})
    (hP : ∀ u ∈ leaves z, u ∈ P) (cov : covers P r.toFinset c.toFinset) {p q : Cell}
    (hp : table 21407937 p = true) (hq : table 21407937 q = false) {i a b : Nat}
    (h : forcedZ r c p q i a b = true) :
    i < 8 ∧ den (getF r c i).1 (getF r c i).2 ∈ leaves z ∧
      den (getF r c i).1 (getF r c i).2 ∈ cert true p z ∧ den (getF r c i).1 (getF r c i).2 ∈ cert false q z := by
  have po (j : Cell) (e : table 21407937 j = true) : j ∈ tv z := vz ▸ e
  have ne (j : Cell) (e : table 21407937 j = false) : j ∉ tv z := by
    rw [vz]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  unfold forcedZ at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hi, h⟩ := h
  refine ⟨hi, ?_⟩
  generalize getF r c i = e at h ⊢
  obtain ⟨e1, m⟩ := e
  cases e1
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨u, hu, up, ub⟩ := positive z p (Fin.ofNat 5 a, p.2) (po _ hp) (ne _ h1)
    obtain ⟨w, hw, wp, wb⟩ := negative z (Fin.ofNat 5 b, q.2) q (po _ h2) (ne _ hq)
    have ueq := row_force cov h3 (hP u (cert_sub _ _ _ hu)) up ub
    have weq := row_force cov h4 (hP w (cert_sub _ _ _ hw)) wp wb
    rw [ueq] at hu
    rw [weq] at hw
    exact ⟨cert_sub _ _ _ hu, hu, hw⟩
  · simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨u, hu, up, ub⟩ := positive z p (p.1, Fin.ofNat 5 a) (po _ hp) (ne _ h1)
    obtain ⟨w, hw, wp, wb⟩ := negative z (q.1, Fin.ofNat 5 b) q (po _ h2) (ne _ hq)
    have ueq := col_force cov h3 (hP u (cert_sub _ _ _ hu)) up ub
    have weq := col_force cov h4 (hP w (cert_sub _ _ _ hw)) wp wb
    rw [ueq] at hu
    rw [weq] at hw
    exact ⟨cert_sub _ _ _ hu, hu, hw⟩

theorem shd_tforced {t : Tr} {H : Tab} {L : List Tab} {Lp : List (Bool × M)} {hf : Cell → Bool}
    (perm : (leaves t).Perm (H :: H :: L))
    (hLm : ∀ u ∈ L, ∃ e ∈ Lp, u = den e.1 e.2) (hH : ∀ p, p ∈ H ↔ hf p = true)
    {p p2 : Cell} {e : Bool × M} {u : Tab} (hu : u ∈ leaves t) (up : p ∈ u) (ub : p2 ∉ u)
    (h : onlyT Lp hf p p2 e = true) : u = den e.1 e.2 ∧ u ∈ L := by
  unfold onlyT at h
  rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hH0, hall⟩ := h
  have hu' := perm.subset hu
  simp only [List.mem_cons] at hu'
  rcases hu' with eH | eH | huL
  · exfalso
    rw [eH] at up ub
    have a1 := (hH p).mp up
    have a2 : hf p2 = false := Bool.eq_false_iff.mpr (fun h' => ub ((hH p2).mpr h'))
    simp [a1, a2] at hH0
  · exfalso
    rw [eH] at up ub
    have a1 := (hH p).mp up
    have a2 : hf p2 = false := Bool.eq_false_iff.mpr (fun h' => ub ((hH p2).mpr h'))
    simp [a1, a2] at hH0
  · obtain ⟨e', he', rfl⟩ := hLm u huL
    have h3 := hall e' he'
    have m1 : memT e' p = true := up
    have m2 : memT e' p2 = false := Bool.eq_false_iff.mpr ub
    rw [m1, m2] at h3
    have e3 : e' = e := by simpa using h3
    subst e3
    exact ⟨rfl, huL⟩

theorem shd_hb (op : Bool) (x y : Bool × M) (p : Cell) :
    p ∈ tv (Tr.node op (Tr.leaf (den x.1 x.2)) (Tr.leaf (den y.1 y.2))) ↔ hb op x y p = true := by
  cases op
  · change p ∈ den x.1 x.2 ∪ den y.1 y.2 ↔ (memT x p || memT y p) = true
    rw [Set.mem_union, Bool.or_eq_true]
    exact Iff.rfl
  · change p ∈ den x.1 x.2 ∩ den y.1 y.2 ↔ (memT x p && memT y p) = true
    rw [Set.mem_inter_iff, Bool.and_eq_true]
    exact Iff.rfl

theorem shd_k2_fam (r c : List M) (hr : r ∈ rows) (hc : c ∈ cols) (E : List Nat)
    (hk : k2fam r c E = true)
    (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (cov : covers (L ++ leaves s).toFinset r.toFinset c.toFinset) (k2 : (leaves s).length = 2) : False := by
  classical
  have r4 := shd_famOK shd_rowsD r hr
  have c4 := shd_famOK shd_colsD c hc
  have hl8 : (tagL r c).length = 8 := by simp [tagL, r4.1, c4.1]
  have fnd := shd_tagL_nodup r4.2.1 c4.2.1
  have famOf : ∀ u ∈ L ++ leaves s, ∃ e ∈ tagL r c, u = den e.1 e.2 := by
    intro u hu
    rcases cov u (List.mem_toFinset.mpr hu) with ⟨m, hm, e⟩ | ⟨m, hm, e⟩
    · exact ⟨(false, m), List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_toFinset.mp hm, rfl⟩), e⟩
    · exact ⟨(true, m), List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_toFinset.mp hm, rfl⟩), e⟩
  have inj := fun {e e' : Bool × M} (he : e ∈ tagL r c) (he' : e' ∈ tagL r c) => shd_fam_inj r4.2.2 he he'
  have Lnd : L.Nodup := (List.nodup_append.mp nd).1
  have dis := List.disjoint_of_nodup_append nd
  obtain ⟨op, a, b, rfl⟩ := shd_two s k2
  have hsl : leaves (Tr.node op (Tr.leaf a) (Tr.leaf b)) = [a, b] := rfl
  obtain ⟨x, hx, rfl⟩ := famOf a (by rw [hsl]; simp)
  obtain ⟨y, hy, rfl⟩ := famOf b (by rw [hsl]; simp)
  obtain ⟨i, hi, rfl⟩ := shd_idx hl8 hx
  obtain ⟨j, hj, rfl⟩ := shd_idx hl8 hy
  have hab : den (getF r c i).1 (getF r c i).2 ≠ den (getF r c j).1 (getF r c j).2 := by
    intro e
    have nd2 := (List.nodup_append.mp nd).2.1
    rw [hsl, e] at nd2
    simp at nd2
  have hij : i ≠ j := fun e => hab (by rw [e])

  have hLm : ∀ u ∈ L, ∃ e ∈ restF r c i j, u = den e.1 e.2 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := famOf u (List.mem_append_left _ hu)
    refine ⟨e, ?_, rfl⟩
    unfold restF
    rw [List.mem_filter]
    refine ⟨he, ?_⟩
    have n1 : e ≠ getF r c i := by
      intro h; subst h; exact dis hu (by rw [hsl]; simp)
    have n2 : e ≠ getF r c j := by
      intro h; subst h; exact dis hu (by rw [hsl]; simp)
    simp [n1, n2]
  have fs : ∀ u ∈ leaves (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
      (Tr.leaf (den (getF r c j).1 (getF r c j).2))), u ∈ free :=
    fun u hu => f u (List.mem_append_right _ hu)
  have cntL : ∀ u ∈ L, (leaves t).count u = 1 := by
    intro u hu
    have hne : H ≠ u := fun e => hL (e ▸ hu)
    rw [perm.count_eq, List.count_cons_of_ne hne, List.count_cons_of_ne hne]
    exact List.count_eq_one_of_mem Lnd hu
  unfold k2fam at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨hW, hcov⟩ := hk
  have hcase := List.all_eq_true.mp (List.all_eq_true.mp hcov i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
    List.any_eq_true] at hcase
  rcases hcase with (hij0 | ⟨w, hw, hav⟩) | (⟨e, he, hre⟩ | ⟨e, he, hte⟩)
  · exact hij (by simpa using hij0)
  ·
    have hv := List.all_eq_true.mp hW w hw
    obtain ⟨vz, fz, pz, cz⟩ := shared_unfold t _ _ L _ v vs perm hL f nd
    have hP : ∀ u ∈ leaves (rep H (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
        (Tr.leaf (den (getF r c j).1 (getF r c j).2))) t), u ∈ (L ++ leaves (Tr.node op
        (Tr.leaf (den (getF r c i).1 (getF r c i).2)) (Tr.leaf (den (getF r c j).1 (getF r c j).2)))).toFinset := by
      intro u hu
      have := pz.subset hu
      rw [List.mem_toFinset]
      simp only [List.mem_append] at this ⊢
      tauto
    have inL : ∀ k, k < 8 → k ≠ i → k ≠ j →
        den (getF r c k).1 (getF r c k).2 ∈ leaves (rep H (Tr.node op (Tr.leaf (den (getF r c i).1 (getF r c i).2))
        (Tr.leaf (den (getF r c j).1 (getF r c j).2))) t) → den (getF r c k).1 (getF r c k).2 ∈ L := by
      intro k hk hki hkj hm
      have := pz.subset hm
      rw [hsl] at this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with ((e | e) | (e | e)) | e
      · exact absurd (shd_getF_inj hl8 fnd hk hi (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hi) e)) hki
      · exact absurd (shd_getF_inj hl8 fnd hk hj (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hj) e)) hkj
      · exact absurd (shd_getF_inj hl8 fnd hk hi (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hi) e)) hki
      · exact absurd (shd_getF_inj hl8 fnd hk hj (inj (shd_getF_mem hl8 hk) (shd_getF_mem hl8 hj) e)) hkj
      · exact e
    have hz0 : dg w 0 = 0 := by
      simp only [zwAvoid, Bool.and_eq_true, beq_iff_eq] at hav
      exact hav.1.1.1.1
    simp only [hz0, beq_self_eq_true, Bool.not_true, Bool.false_or] at hv
    simp only [zwValid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
    simp only [zwAvoid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hav
    obtain ⟨⟨⟨⟨hp, hq⟩, h12⟩, f1⟩, f2⟩ := hv
    obtain ⟨⟨⟨⟨_, n1⟩, n2⟩, n3⟩, n4⟩ := hav
    obtain ⟨k1, m1, t1, u1⟩ := shd_zforced vz hP cov hp hq f1
    obtain ⟨k2', m2, t2, u2⟩ := shd_zforced vz hP cov hp hq f2
    have c1 := cz _ (inL _ k1 n1 n2 m1)
    have c2 := cz _ (inL _ k2' n3 n4 m2)
    have e12 := cross_unique1 _ _ _ c1 c2 t1 u1 t2 u2
    exact h12 (shd_getF_inj hl8 fnd k1 k2' (inj (shd_getF_mem hl8 k1) (shd_getF_mem hl8 k2') e12))
  ·
    simp only [rankE, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hre
    obtain ⟨⟨⟨_, _⟩, _⟩, hrk⟩ := hre
    have hk3 : LB (unsepP (restF r c i j)) (unsepQ (restF r c i j)) 3 :=
      fun z hz h1 h2 => le_trans hrk (rk_sound _ _ z hz h1 h2)
    have := shared_rect t _ H L (restF r c i j) v vs perm hLm fs hk3
    rw [hsl] at this
    simp at this
  ·
    simp only [tlE, Bool.and_eq_true, beq_iff_eq] at hte
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, hw0⟩, hw1⟩ := hte
    have hH : ∀ p, p ∈ H ↔ hb op (getF r c i) (getF r c j) p = true := by
      intro p; rw [← vs]; exact shd_hb op _ _ p
    have key : ∀ w o, twOK r c i j op w o = true → False := by
      intro w o hw
      simp only [twOK, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
          decide_eq_true_eq] at hw
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hpa⟩, hqa⟩, hpb⟩, hqb⟩, k1⟩, k2'⟩, h12⟩, o1⟩, o2⟩, o3⟩, o4⟩ := hw
      have po (j : Cell) (e : table 21407937 j = true) : j ∈ tv t := v ▸ e
      have ne (j : Cell) (e : table 21407937 j = false) : j ∉ tv t := by
        rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
      obtain ⟨u1, hu1, up1, ub1⟩ := positive t _ _ (po _ hp) (ne _ hpa)
      obtain ⟨w1, hw1, wp1, wb1⟩ := negative t _ _ (po _ hqa) (ne _ hq)
      obtain ⟨u2, hu2, up2, ub2⟩ := positive t _ _ (po _ hp) (ne _ hpb)
      obtain ⟨w2, hw2, wp2, wb2⟩ := negative t _ _ (po _ hqb) (ne _ hq)
      obtain ⟨eu1, Lu1⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hu1) up1 ub1 o1
      obtain ⟨ew1, _⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hw1) wp1 wb1 o2
      obtain ⟨eu2, Lu2⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hu2) up2 ub2 o3
      obtain ⟨ew2, _⟩ := shd_tforced perm hLm hH (cert_sub _ _ _ hw2) wp2 wb2 o4
      rw [eu1] at hu1 Lu1
      rw [ew1] at hw1
      rw [eu2] at hu2 Lu2
      rw [ew2] at hw2
      have e12 := cross_unique1 _ _ _ (cntL _ Lu1) (cntL _ Lu2) hu1 hw1 hu2 hw2
      exact h12 (shd_getF_inj hl8 fnd k1 k2' (inj (shd_getF_mem hl8 k1) (shd_getF_mem hl8 k2') e12))
    cases op
    · exact key _ _ hw0
    · exact key _ _ hw1

theorem shared_k2 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k2 : (leaves s).length = 2) : False := by
  obtain ⟨r, hr, c, hc, _, cov⟩ := shared_family t s H L v vs perm hL f nd sz
  obtain ⟨g, -, hg⟩ := zip_sound k2OK r hr
  obtain ⟨we, -, hwe⟩ := zip_sound hg c hc
  exact shd_k2_fam r c hr hc we hwe t s H L v vs perm hL f nd cov k2

theorem shd_allH (t : Tr) (H : Tab) (h : ∀ u ∈ leaves t, u = H) : tv t = H := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    change (if op then tv a ∩ tv b else tv a ∪ tv b) = H
    rw [ha, hb]
    cases op <;> simp

theorem shared_k1 (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) (k1 : (leaves s).length ≤ 1 ∨ 8 ≤ (leaves s).length) :
    False := by
  classical
  have sz' : L.length + (leaves s).length ≤ 8 := by simpa using sz
  rcases k1 with k1 | k8
  · obtain ⟨vz, fz, pz, _⟩ := shared_unfold t s H L _ v vs perm hL f nd
    apply formula9 (rep H s t) vz fz
    rw [pz.length_eq]
    simp only [List.length_append]
    omega
  · have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL0
    have allH : ∀ u ∈ leaves t, u = H := by
      intro u hu
      simpa using perm.subset hu
    have tH : tv t = H := shd_allH t H allH
    exact formula9 s ((vs.trans tH.symm).trans v) (fun u hu => f u (by simpa using hu)) (by omega)

theorem gap_shared (t s : Tr) (H : Tab) (L : List Tab) (v : tv t = {p | table 21407937 p = true})
    (vs : tv s = H) (perm : (leaves t).Perm (H :: H :: L)) (hL : H ∉ L)
    (f : ∀ u ∈ L ++ leaves s, u ∈ free) (nd : (L ++ leaves s).Nodup)
    (sz : (L ++ leaves s).length ≤ 8) : False := by
  by_cases h1 : (leaves s).length ≤ 1 ∨ 8 ≤ (leaves s).length
  · exact shared_k1 t s H L v vs perm hL f nd sz h1
  · by_cases h2 : (leaves s).length = 2
    · exact shared_k2 t s H L v vs perm hL f nd sz h2
    · exact shared_k3 t s H L v vs perm hL f nd sz (by omega) (by omega)

private theorem exclude8 (gs : List G) (budget : gs.length ≤ 8)
    (out : {p | table 21407937 p = true} ∈ gs.foldl step free) : False := by
  have lb := lb69
  rcases reduce _ lb gs budget out with ⟨z,v,f,_,sz⟩ | ⟨t,s,H,L,v,vs,perm,hL,f,nd,sz⟩
  · exact formula9 z v f sz
  · exact gap_shared t s H L v vs perm hL f nd sz

end PEqualNP.Outside.L_meta_69732

open PEqualNP.Outside.L_meta_69732

theorem PEqualNP.Outside.L_meta_69732 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 21407937 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  intro ⟨gs,len,h⟩
  exact exclude8 gs len h
