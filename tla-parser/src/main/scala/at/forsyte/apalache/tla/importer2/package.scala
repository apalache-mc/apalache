package at.forsyte.apalache.tla

/**
 * This package translates TLA+ specifications to the intermediate representation in three steps:
 *
 *   1. [[importer2.SanyImporter]] parses the modules with SANY and translates them one to one. The result has the same
 *      modules, declarations, and names as the text, so we can print it and parse it again, see `TestRoundTrip`.
 *   1. [[importer2.ModuleRewiring]] replaces the definitions of several standard modules with the definitions by
 *      Apalache.
 *   1. [[importer2.ModuleFlattener]] translates all modules into a single one, without EXTENDS, INSTANCE, LOCAL, and
 *      `@`.
 *
 * Only the first step depends on SANY. The other two steps translate the intermediate representation into itself.
 */
package object importer2 {}
