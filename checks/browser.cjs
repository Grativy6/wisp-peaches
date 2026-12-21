'use strict'
const assert = require('node:assert/strict')
const {chromium} = require('playwright')
const {pathToFileURL} = require('node:url')
const {resolve} = require('node:path')
const records = require('./traces.json')

async function test() {
  const browser = await chromium.launch({headless:true,channel:'chrome'})
  try {
    const page = await browser.newPage({offline:true})
    page.setDefaultTimeout(4500)
    const errors = []
    page.on('pageerror', e => errors.push(String(e)))
    page.on('request', r => { if (!r.url().startsWith('file:')) errors.push(r.url()) })
    await page.goto(pathToFileURL(resolve(__dirname,'../examples/index.html')).href)
    const text = id => page.textContent('#'+id)
    const scene = id => page.click('[data-scene="'+id+'"]')
    for (const width of [320,390,760,1180]) {
      await page.setViewportSize({width, height:840})
      await page.selectOption('#word','76657')
      await page.uncheck('#swap')
      await page.click('#lost')
      await scene('straight')
      const options = await text('answer')
      assert.equal(options, '(1, 1)  (2, 3)\n(1, 3)  (2, 1)')
      await scene('crossed')
      assert.equal(await text('answer'),options)
      assert.equal(await text('sum'),'Quotient sum = 3')
      await page.click('#keep')
      assert.equal(await text('answer'),options.split('\n')[1])
      await page.click('#flip')
      assert.equal(await text('result'),'Wrong pairing')
      assert.match(await text('judgment'),/fails on 01/)
      await page.click('#flip')
      await scene('tie')
      assert.equal(await text('answer'),'(1, 1)  (1, 3)')
      assert.equal(await page.isVisible('#ledger'),false)
      assert.equal(await page.isDisabled('#keep'),true)
      await scene('straight')
      await page.click('#keep')
      for (const [word,runs] of Object.entries(records)) {
        await page.selectOption('#word',word)
        for (const [input,rows] of Object.entries(runs)) {
          await page.setChecked('#swap',input[0]==='1')
          const crossed = input[0]!==input[1]
          await scene(crossed?'crossed':'straight')
          const cells = await page.locator('#steps tr').evaluateAll(rs =>
            rs.map(r => Array.from(r.cells).slice(1).map(c => Number(c.textContent))))
          assert.deepEqual(cells,[[+input[0],+input[1],0],...rows.map(r=>r.slice(1))])
          const bit = rows[3][3]
          assert.equal(await text('answer'),options.split('\n')[bit])
          assert.equal(await text('result'),Boolean(bit)===crossed?'The pairing is back':'Wrong pairing')
          assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
        }
      }
      console.log('PASS 24 traces, piles, altered word, tie and reversals at',width)
    }
    assert.deepEqual(errors,[])
    console.log('PASS offline interaction')
  } finally { await browser.close() }
}
test().catch(e=>{console.error(e);process.exitCode=1})
